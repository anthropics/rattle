
























































































































                        "step {step}, name {n}: the blocks it joins"
                        ..Frame::default()
                        .collect();
                        .filter_map(|at| bound(at, n))
                        .rev()
                        answered, asked,
                        assoc: Assoc::Left,
                        false => Visible::Global(GlobalId(step)),
                        frame: 0,
                        kind: ResKind::Def,
                        level: step % 7,
                        locals_base: frames.last().map_or(0, |f| f.locals_base) + rnd(2),
                        module: module.then_some(ModuleId(step)),
                        name: NAMES[rnd(NAMES.len())].to_string(),
                        pending.extend(hidden, &mut ops);
                        tok: TokIx(step),
                        top.push((name, step, opened));
                        true => Visible::Opened(step),
                        || f.block.is_some()
                        || waits.is_none() && !to_share
                    !header.is_asked_for(name, false) && (named || header.denotes(name).is_some())
                    !matches!(it.1, Takes::Line(..))
                    &mut ops,
                    (!f.lines.hide.iter().any(|it| it == name)).then_some(())?;
                    (pending.iter().filter(|p| p.name == n).map(|p| p.tok)).collect();
                    );
                    .and_then(|f| f.fixities.get("◌+◌").map(|(fx, _)| *fx));
                    .find_map(|at| Some((at, bound(at, n)?)));
                    .rev()
                    _ => group.members.push(member),
                    _ => return None,
                    assert_eq!(
                    assert_eq!(frames.bind_top(name.into(), v, &mut ops).is_ok(), fresh);
                    denotes,
                    f.names.insert(name.clone(), v.clone());
                    fixity,
                    frames.declare_fixity("◌+◌".into(), fixity, TokIx(step), &mut ops);
                    frames.push(frame, &mut ops);
                    frames.truncate(to, &mut ops);
                    hidden = true;
                    if fresh {
                    if rnd(2) == 0 {
                    let (name, opened) = (NAMES[rnd(NAMES.len())], rnd(5) == 0);
                    let answered: Vec<u32> = frames.joining(n).map(number).collect();
                    let asked: Vec<u32> = (from..model.len())
                    let at = if opened { model.len() - 1 } else { scope };
                    let fixity = Fixity {
                    let frame = Frame {
                    let fresh = !top.iter().any(|(m, ..)| *m == name);
                    let from = model.iter().rposition(|(module, _)| !module).unwrap_or(0);
                    let hidden = pending.remove_if(|p| p.tok.0 % 2 == odd, &mut ops);
                    let module = rnd(3) != 0;
                    let odd = rnd(2) as u32;
                    let scope = model.iter().rposition(|(module, _)| !module).unwrap_or(0);
                    let shared = f.shared.entry(name.clone()).or_default();
                    let to = rnd(frames.len() + 1);
                    let top = &mut model[at].1;
                    let v = match opened {
                    members,
                    model.push((module, Vec::new()));
                    model.truncate(to);
                    ops.bind(&i.spelling, Layer::Frame);
                    ops.bind(&name, Layer::Frame);
                    Pending {
                    return None;
                    return waits.filter(|&(_, takes, at)| !yields(at, takes));
                    return waits;
                    shared.0.extend(new);
                    shared.1 = true;
                    Some((m.global, Clash::Fixity(m.fixity)))
                    Some(at) if came == Came::Asked => group.members[at] = member,
                    Visible::Cons(gs) if gs.len() == 1 => gs[0],
                    Visible::Global(g) => *g,
                    }
                    }
                    },
                    };
                    };
                    };
                "antt's index of the group's members points `{name}` at a member of another name: a bug in antt, not in your text"
                "antt's index of the hidden names points `{name}` at an entry of another name: a bug in antt, not in your text"
                "step {step}: the operator index tracks the blocks"
                && (here.as_ref()).is_none_or(|here| !self.has_one_of_its_type(&here.it, *it))
                (0..model.len()).any(|at| bound(at, "◌+◌").is_some()),
                (model[at].1.iter().find(|(m, ..)| *m == n)).map(|&(_, k, _)| k)
                (None, true) => return tables.then_some((at, Module::Table)),
                (self.fixity(it.at, name)).filter(|_| self.open[it.at].shared.contains_key(name))
                (Some(_), Some(Visible::Cons(all))) => &all[..],
                (Some(k), _) => return Some((at, Module::Block(*k))),
                (Visible::Cons(new), Some(Visible::Cons(_))) => {
                ),
                .wrapping_add(1442695040888963407);
                .wrapping_mul(6364136223846793005)
                // (a second line gives the name to the same module, or is refused)
                // (outside named blocks such a line hides no constructor)
                0 => hidden.truncate(rnd(hidden.len() + 1)),
                0 => pending.truncate(rnd(pending.len() + 1), &mut ops),
                1 => {
                2 => {
                4 => {
                [m] if m.came == Came::Unasked && !asked(m.global) => Some((s.clone(), m.global)),
                _ => &[],
                _ => hidden.push(NAMES[rnd(NAMES.len())].to_string(), whys[rnd(whys.len())]),
                _ => None,
                _ => pending.push(
                _ => tables = false,
                _ => {
                _ => {
                _ => {}
                _ if !own && f.names.contains_key(name) => return None,
                _ if f.block.is_some() => return None,
                _ if f.lines.bring(&name) && !f.names.contains_key(&name) => {
                _ if f.lines.imports.denotes(name).is_none() => {}
                _ if f.lines.itself.contains(name) => passed = true,
                _ if it.1 == Takes::Alias => !f.lines.qualifiers.has(&Unmarked::of(name)),
                _ if passed && f.below.get(name).is_some_and(alias) => return None,
                assert!(hidden.why(n) == first, "step {step}, name {n}");
                assert!(hidden.whys(n).eq(compared), "step {step}, name {n}");
                assert_eq!(answered, asked, "step {step}, name {n}");
                assert_eq!(frames.local_fixity("◌+◌", level), walked, "step {step}");
                assert_eq!(indexed, compared, "step {step}, name {n}");
                assert_eq!(last, compared.last().copied(), "step {step}, name {n}");
                continue;
                cs.extend(more);
                f.operators.insert(name.to_string());
                false => None,
                false if fixity_matters && m.fixity != i.fixity => {
                group.settle(&i.spelling, data_type_of, ops);
                grp.members.iter().any(asked).then(|| (s.clone(), g))
                hidden == name,
                if !model.is_empty() {
                if !modules && f.has_a_module(at, name) {
                if group.denotes_operator() {
                if takes != Takes::Constructor && !yields(at, takes) {
                it = Cow::Owned(Visible::Cons(all.copied().collect()));
                k if k < 2 || frames.is_empty() => {
                let (denotes, fixity) = resolve(&members, data_type_of);
                let all = around.iter().chain(beside).chain(all);
                let answered = frames.innermost(n).map(|it| (it.at, number(&it.it)));
                let asked = (0..model.len())
                let asked = |m: &Member| m.global == g && m.came == Came::Asked;
                let beside = beside.iter().filter(|it| !all.contains(it));
                let compared = hidden.iter().filter(|(h, _)| h == n).map(|(_, why)| *why);
                let compared: Vec<TokIx> =
                let first = hidden.iter().find(|(h, _)| h == n).map(|(_, why)| *why);
                let g = match &grp.denotes {
                let group = ImportGroup {
                let indexed: Vec<TokIx> = pending.named(n).map(|p| p.tok).collect();
                let last = pending.named(n).next_back().map(|p| p.tok);
                let members = vec![member];
                let taken = Vec::from_iter(all.extract_if(.., |it| which(it)));
                let unasked = |m: &Member| m.global == i.global && m.came == Came::Unasked;
                let walked = (frames.iter().rev().find(|f| f.locals_base <= level))
                line && at == FILE && matches!(own, Some(Visible::Cons(it)) if it.is_empty());
                match group.members.iter().position(unasked) {
                move |it: &(&str, _)| self.module_past(it.0, true).map(|it| it.0) == Some(at);
                names.insert(name, v);
                None => {}
                Ok(())
                Ok(())
                ops.bind(&name, Layer::Frame);
                ops.is_part("+", u32::MAX),
                ops.touch();
                out.push((at as usize, Below::from_iter([(name, taken)])));
                p.name == name,
                self.dropped(len, name_at);
                self.enter(name_at(at), at);
                self.groups.insert(i.spelling, group);
                self.of.insert(name.to_string(), vec![at as u32]);
                Some(_) => return waits,
                Some(_) if f.lines.imports.is_asked_for(name, at > HEADER) => {
                Some(Visible::Cons(_)) if f.lines.imports.is_asked_for(name, at > HEADER) => {
                true => Some((m.global, Clash::OneType(its))),
                true if at == FILE => {
                waits = waits.or(Some((tok, takes, at)));
                || f.below.get(name).is_some_and(|it| !it.is_empty())
                || f.has_a_module(at, name)
                || f.lines.imports.denotes(name).is_some() && !f.lines.itself.contains(name)
                }
                }
                }
                }
                }
                }
                }
                }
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
            !hidden.contains(it)
            "antt's index of a list's names does not hold `{name}` at the position being removed: a bug in antt, not in your text"
            "antt's scope checker opened a block under fewer local names than the block around it: a bug in antt, not in your text"
            "the group outgrew SHORT only {grew_long} times"
            "the list outgrew SHORT only {grew_long} times"
            && !self.open[it.at + 1..at].iter().any(declares))
            && (name.starts_with(antt_text::atoms::HOLE) || name.ends_with(antt_text::atoms::HOLE));
            && (self.open[HEADER].lines.imports).is_asked_for(name, it.at > HEADER)
            (!hidden || !f.lines.imports.is_asked_for(name, at > HEADER)).then_some(())?;
            ((seed >> 33) as usize) % n
            (false, true) => ops.bind(spelling, Layer::Frame),
            (None, v) => {
            (self.binding_in(at).names).insert(name.into(), Visible::Cons(Vec::new()));
            (self.open.get(FILE + 1)).is_some_and(|it| it.module == Some(ModuleId::OF_THE_LINE));
            (self.open.last()).is_none_or(|around| around.locals_base <= frame.locals_base),
            (self.open[at].shared.get_mut(&name).into_iter()).for_each(|it| it.2.truncate(hidden));
            (self.outward()).filter_map(|(at, f)| Some((at, f.lines.imports.spelling_of(g)?)));
            (self.places).shrunk(&name, self.names.len(), |at| self.names[at].0.as_str());
            (self.places).shrunk(&p.name, self.members.len(), name_at);
            (Some(_), _) => Err(name),
            (Some(_), Some(&around)) if frame.block.is_none() => around,
            (Some(Visible::Cons(cs)), Visible::Cons(more)) => {
            (true, false) => ops.unbind(spelling, Layer::Frame),
            );
            );
            );
            *below = all;
            *why
            .collect()
            .collect()
            .collect();
            .filter(|(_, g)| g.denotes_operator())
            .filter(|(_, grp)| grp.members.iter().any(|m| m.came == Came::Asked))
            .filter(|(_, grp)| grp.members.iter().any(|m| m.global == g))
            .filter_map(|(s, grp)| match grp.members[..] {
            .filter_map(|(s, grp)| {
            .filter_map(|name| Some((name.to_string(), self.constructors(name)?)));
            .find_map(|m| m.fixity.filter(|_| m.global == global))
            .find_map(|m| match data_type_of(m.global)? == its {
            .flat_map(|&at| self.open[at as usize].names.sorted())
            .groups
            .imports
            .into_iter()
            .lines
            .map(|(k, _)| k.as_str())
            .map(|(s, _)| s.as_str())
            .map(|(s, _)| s.as_str())
            .map(|(spelling, _)| spelling.as_str())
            .partition(which);
            .passes(name, g)
            .sorted()
            // (a named block's first line is read before it takes a name)
            // what it denotes may still have changed (one more constructor)
            _ => (self.top(), &[][..]),
            _ => at,
            _ => None,
            _ => ops.touch(),
            _ => unreachable!("nothing else is bound here"),
            all.append(below);
            all.find(|it| it.global == g).map_or(theirs, |it| it.fixity)
            all.is_some_and(|it| it.iter().any(|it| it.1 == Takes::Declaration))
            assert!(
            assert!(
            assert!(frames.innermost("z").is_none());
            assert!(hidden.why("z").is_none());
            assert!(pending.named("z").next().is_none());
            assert_eq!(
            assert_eq!(frames.len(), model.len(), "step {step}");
            assert_eq!(hidden.places.kept, hidden.len() > SHORT, "step {step}");
            assert_eq!(pending.places.kept, pending.len() > SHORT, "step {step}");
            came,
            f.below.remove(&*name);
            f.lines.qualifiers.in_words().filter(holds)
            f.names.contains_key(name)
            f.shared.entry(name.clone()).or_default();
            false => !applies || fixity == brought(*g),
            false => _ = (self.passing).insert(i.spelling.clone(), (i.global, i.passes.clone())),
            false => at > HEADER && self.lines.qualifiers.has(&Unmarked::of(name)),
            false => self.open[it.at].lines.imports.fixity(name),
            fixity: i.fixity,
            for at in if self.kept { len - 1 } else { 0 }..len {
            for f in &mut self.open[scope + 1..] {
            for level in 0..=frames.last().map_or(0, |f| f.locals_base + 1) {
            for n in NAMES {
            for n in NAMES {
            for n in NAMES {
            global: i.global,
            grew_long += usize::from(hidden.len() > SHORT && !was_long);
            grew_long += usize::from(pending.len() > SHORT && !was_long);
            grew_long > 20,
            grew_long > 20,
            if len <= SHORT {
            if let (Visible::Cons(all), 1..) = (&*it, around.len() + beside.len()) {
            if let Some(&(tok, takes)) = all.min_by_key(|it| yields(at, it.1)) {
            if let Some(all) = self.open[at as usize].below.get_mut(name) {
            it = self.means_around(it.at, name, false)?;
            it @ Visible::Cons(all) if !all.is_empty() => Some((all.iter().any(since), it)),
            it @ Visible::Global(g) => Some((since(g), it)),
            last == Some(at as u32),
            let (hidden, why) = &self.names[at as usize];
            let (mut it, shared) = (Cow::Borrowed(it), f.shared.get(name));
            let (name, _) = self.names.pop().expect("nonempty");
            let (own, bound) = (own.is_some(), shared.is_some_and(|it| it.1));
            let (own, brought) = (f.names.get(name), f.lines.imports.denotes(name));
            let alias = |it: &Vec<(_, Takes)>| it.iter().any(|it| it.1 == Takes::Alias);
            let all = f.below.get(name).filter(|_| f.block.is_some());
            let all = f.below.get(name).into_iter().flatten().filter(counts);
            let around = shared.map_or(&[][..], |it| &it.0);
            let below = self.binding_in(at).below.entry(name).or_default();
            let beside = match (own, brought) {
            let bound = own || bound;
            let bound = |at: usize, n: &str| {
            let counts = |it: &&(TokIx, Takes)| match it.1.declares() {
            let f = &mut self.open[k as usize];
            let hidden = self.open[at].shared.get(&name).map_or(0, |it| it.2.len());
            let holds =
            let mut all = self.lines().flat_map(|it| it.imports.members(name));
            let name_at = |at: usize| self.members[at].name.as_str();
            let own = f.names.get(name);
            let own = own.filter(|_| !to_share);
            let p = &self.members[at as usize];
            let p = self.members.pop().expect("nonempty");
            let shared = f.shared.entry(name.into()).or_default();
            let Some(it) = own.or(brought) else {
            let to_share =
            match (&v, f.lines.imports.denotes(&name)) {
            match (f.blocks.get(name), f.lines.qualifiers.has(&plain)) {
            match own.or(f.lines.imports.denotes(name)) {
            match rnd(4) {
            match rnd(8) {
            match rnd(8) {
            named |= f.block.is_some() && !(f.below.is_empty() && f.blocks.is_empty());
            None => (&self.members[..], &[][..]),
            None => (&self.names[..], &[][..]),
            None => {
            None => {
            ops.bind(name, Layer::Frame);
            ops.unbind(&p.name, Layer::Pending);
            ops.unbind(&p.name, Layer::Pending);
            p
            return Some(Meant { at, it, own, bound });
            return;
            section.declared.extend(items.iter().copied());
            seed = seed
            self.binding.insert(place, at as u32);
            self.kept = true;
            self.leave(name, len);
            self.leave(name_at(at), at);
            self.pop(ops);
            self.push(p, ops);
            self.share((at, &name), (fixity, [own, false]), ops);
            shared.0.retain(|it| !brought.contains(it));
            Some(group) => {
            Some(of_name) => of_name.push(at as u32),
            Some(places) => (&[][..], places),
            Some(places) => (&[][..], places),
            true => _ = self.passing.remove(&i.spelling),
            true => at > FILE,
            true => fixity == theirs || own && theirs.is_none(),
            true => self.fixity(self.holder(it.at, name), name).or_else(|| {
            unreachable!("they are constructors")
            Visible::Cons(all) => (self.scope(), &all[..]),
            Visible::Global(g) => (self.scope(), std::slice::from_ref(g)),
            Visible::Global(g) => g.0,
            Visible::Opened(k) => *k,
            was_long = hidden.len() > SHORT;
            was_long = pending.len() > SHORT;
            |(at, it): &(usize, &str)| self.means(it).is_some_and(|it| it.own || it.at == *at);
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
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
            };
            };
            };
            };
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self.binding_in(at).lines
        &mut self.open[at]
        &self,
        &self.members
        &self.names
        &self.open
        (!it.own).then_some(it)
        (at, name): (usize, &str),
        (at..self.open.len()).rfind(its).unwrap_or(at)
        (fixity, [own, applies]): (Option<Fixity>, [bool; 2]),
        (frame.operators()).for_each(|it| ops.unbind(it, Layer::Frame));
        (matches!(*it.it, Visible::Cons(_))
        (own.map(|it| it.0.as_str())).chain(self.lines.imports.operators(is_operator_name))
        (self.binding).pop_if(|at| *at as usize == self.open.len());
        (self.binding.iter())
        (self.binding.iter()).flat_map(|at| self.open[*at as usize].twice.iter().copied())
        (self.binding.iter()).map(|&at| &self.open[at as usize].lines)
        (self.binding.iter().rev()).map(|&at| (at as usize, &self.open[at as usize]))
        (self.denotes, self.fixity) = resolve(&self.members, data_type_of);
        (self.groups.get(name).into_iter().flat_map(|g| &g.members))
        (self.groups.sorted())
        (self.groups.sorted())
        (self.groups.sorted_where(|k| is_op(k)))
        (self.groups.sorted_where(|s| is_operator_name(s)))
        (self.innermost(name)).is_some_and(|it| it.at == FILE) && self.of_the_module(name).is_some()
        (self.kept).then(|| self.of.get(name).map_or(&[][..], Vec::as_slice))
        (self.means(name)).filter(|it| matches!(*it.it, Visible::Cons(_)) && it.at >= self.scope())
        (self.outward().take_while(move |it| it.0 >= from)).map(|it| it.1)
        (self.places).dropped(self.members.len(), |at| self.members[at].name.as_str());
        (self.places).grown(self.members.len(), |at| self.members[at].name.as_str());
        (self.places).grown(self.members.len(), |at| self.members[at].name.as_str());
        (self.places).grown(self.names.len(), |at| self.names[at].0.as_str());
        (self.qualifiers().into_iter()).find(|it| it.1.module == module)
        (self.spellings()).chain(self.lines().flat_map(|it| it.imports.spellings()))
        );
        );
        );
        );
        .then_some(it)
        // (a binary search is valid: a block never opens under fewer locals than the block around it,
        // (a block of the model: whether it is a module's body; its names, each with a number and
        // (a line of a `mod _` block around that takes the name is refused, or this declaration was: then it hides what that brought)
        // (how many times the list grew past SHORT, so that an index is kept, and whether it is past
        // (of `⟨◌⟩`, or of a name that is no operator's, no fixity is ever read)
        // (outside named blocks a line that applies nothing hides the prelude's names alone)
        // (the members that stay change position, so the index is dropped here and built again below)
        // (under a `module` line, a name that the file is still to share yields to the lines below)
        // defensively: a frame's opening is a change to what `local_fixity` reads (no frame
        // opens at or below a live operator-named local today — a module's opens before its
        // parameters — but the index's cache should not rest on that)
        // SHORT now)
        // whether an `open` brought it)
        // which `push` asserts)
        1 => Visible::Global(hits[0]),
        1 if is_con(&hits[0]) => Visible::Cons(hits),
        _ => Visible::Ambiguous(hits),
        _ if hits.iter().all(is_con) => Visible::Cons(hits),
        all
        all.filter(holds).map(|it| it.1).min()
        all.sort_by_key(|it| it.0);
        assert!(
        assert!(
        assert!(
        assert!(
        came: Came,
        compared.map(|(_, why)| *why).chain(indexed)
        data_type_of: DataTypeOf<'_>,
        data_type_of: DataTypeOf<'_>,
        few.iter().filter(move |p| p.name == name).chain(indexed)
        Fixity, Frame, Frames, Hidden, Hiddens, OpIndex, Pending, Pendings, SHORT, TokIx, Visible,
        fixity: Fixity,
        for &at in &self.binding {
        for &k in (self.binding.iter().rev()).take_while(|k| **k as usize > at) {
        for (at, f) in self.outward() {
        for (at, f) in self.outward() {
        for (at, f) in self.outward().skip_while(|it| it.0 >= from) {
        for (fixity, own, name) in Vec::from_iter(all) {
        for (name, mut all) in names.into_sorted() {
        for at in (0..if self.kept { len } else { 0 }).rev() {
        for p in &taken {
        for p in ps {
        for p in self.members.iter().skip(n) {
        for step in 0..20_000_u32 {
        for step in 0..5000 {
        for step in 0..5000_u32 {
        found.first().copied()
        found.sort_unstable();
        frame.operators().for_each(|it| ops.bind(it, Layer::Frame));
        hits.retain(|m| m.came == Came::Asked);
        i: &Import,
        i: Import,
        if here.is_none() && !new.is_empty() {
        if is_operator_name(name) {
        if len > SHORT {
        if let (Visible::Cons(_), Some(Visible::Cons(_))) = (&v, f.lines.imports.denotes(&name)) {
        if let Err(place) = self.binding.binary_search(&(at as u32)) {
        if let Some(section) = self.open.get_mut(FILE + 1).filter(|_| at == FILE) {
        if let Some(Visible::Cons(brought)) = f.lines.imports.denotes(name) {
        if self.kept {
        its.map_or(Passes::default(), |it| it.1.clone())
        its_block.fixities.get(name).map(|(fx, _)| *fx)
        let (at, f) = (self.top(), &self.open[self.top()]);
        let (at, items) = match &v {
        let (few, places) = match self.places.places(name) {
        let (few, places) = match self.places.places(name) {
        let (mut frames, mut ops) = (Frames::default(), OpIndex::default());
        let (mut grew_long, mut was_long) = (0, false);
        let (mut grew_long, mut was_long) = (0, false);
        let (mut pending, mut ops) = (Pendings::default(), OpIndex::default());
        let (mut waits, mut named) = (None, false);
        let (new, hidden): (Vec<_>, Vec<_>) = all.iter().copied().filter(new).partition(alike);
        let (plain, mut tables, mut passed) = (Unmarked::of(name), true, false);
        let (taken, kept): (Vec<Pending>, Vec<Pending>) = std::mem::take(&mut self.members)
        let (theirs, read) = (self.fixity_of(&around, name), takes_a_fixity(name));
        let alike = |a: &GlobalId| *a == it || sort.is_some() && self.sorts.get(a) == sort;
        let alike = |g: &GlobalId| match read {
        let all =
        let all = (all.filter(|name| !f.has_a_module(at, name)))
        let all = (f.names.sorted().map(|it| &**it.0)).chain(f.lines.imports.spellings());
        let all = all.map(|(name, it)| (self.fixity_of(&it, &name), it.own, name));
        let all = self.outward().flat_map(|(at, f)| {
        let asked = |g| members().any(|m| m.global == g && m.came == Came::Asked);
        let at = self.means(name).filter(|it| !it.own).map(|it| it.at);
        let at = self.module_past(name, true)?.0;
        let at = self.open.len() as u32;
        let bound = around.bound && !new.is_empty();
        let brought = |g| {
        let compared = few.iter().filter(move |(hidden, _)| hidden == name);
        let declares = |f: &Frame<'_>| {
        let denoted_one = self.denotes_operator();
        let f = &mut self.open[at];
        let f = self.binding_in(at);
        let fixity_matters = is_operator_name(name)
        let frame = self.open.pop()?;
        let from = self.scope();
        let header = &self.open[HEADER].lines.imports;
        let here = (self.means_around(at + 1, name, false)).filter(|it| it.at == at);
        let hidden = (self.open[at].shared.get(name)).map_or(&[][..], |it| &it.2);
        let holds =
        let indexed = places.iter().map(move |&at| {
        let indexed = places.iter().map(move |&at| {
        let it = self.means_around(at, name, false)?;
        let its = data_type_of(i.global)?;
        let its = self.passing.get(name).filter(|it| it.0 == g);
        let its = |k: &usize| self.scope_of(*k) == at && self.open[*k].operators.contains(name);
        let its_block = self.open[..opened_by_then].last()?;
        let last = self.of.get_mut(name).and_then(Vec::pop);
        let line =
        let member = Member {
        let members = || self.groups.sorted().flat_map(|(_, grp)| &grp.members);
        let mut all = Vec::from_iter(all);
        let mut found: Vec<&str> = self
        let mut hidden = false;
        let mut hidden = Hiddens::default();
        let mut it = self.means(name)?;
        let mut model: Vec<Block> = Vec::new();
        let mut named = self.outward().filter(|it| it.1.block.is_some());
        let mut out = Vec::new();
        let mut rnd = random();
        let mut rnd = random();
        let mut rnd = random();
        let mut seed = 0x9e37_79b9_7f4a_7c15_u64;
        let name = i.spelling.as_str();
        let names = &mut f.names;
        let new = |it: &GlobalId| {
        let number = |v: &Visible| match v {
        let opened_by_then = self.open.partition_point(|f| f.locals_base <= level);
        let own = self.names.sorted_where(|it| is_operator_name(it));
        let scope = self.scope();
        let section = (self.open.get(FILE + 1)).filter(|_| self.scope_of(FILE + 1) == FILE);
        let shared = self.open[at].shared.entry(name.into()).or_default();
        let since = |g: &GlobalId| section.is_some_and(|it| it.declared.contains(g));
        let Some(around) = self.constructors_around(at, name) else {
        let sort = self.sorts.get(&it);
        let top = self.open.last_mut().expect("a frame");
        let Visible::Cons(all) = &*around.it else {
        let whys = [Hidden::OwnWhere, Hidden::SiblingsWhere, Hidden::Fields];
        let yields = |at: usize, it| matches!(it, Takes::Line(..)) && self.open[at].block.is_none();
        match (denoted_one, self.denotes_operator()) {
        match (names.get_mut(&name), v) {
        match i.passes.is_empty() {
        match it.own {
        match self.blocks.contains_key(name) {
        match self.groups.get_mut(&i.spelling) {
        match self.of.get_mut(name) {
        match self.open[FILE].names.get(name)? {
        matches!(self, Takes::Declaration | Takes::Constructor)
        matches!(self.denotes, Visible::Global(_) | Visible::Cons(_))
        matches!(these, Visible::Cons(all) if all.iter().any(alike))
        move |n| {
        name: &'a str,
        name: String,
        name: String,
        named.any(|(at, f)| {
        None
        None
        ops.bind(&p.name, Layer::Pending);
        ops.touch();
        ops.touch();
        ops.touch();
        ops.touch();
        ops: &mut OpIndex,
        ops: &mut OpIndex,
        ops: &mut OpIndex,
        ops: &mut OpIndex,
        ops: &mut OpIndex,
        out
        own || self.held_against(name).next().is_some()
        self.beside().filter_map(move |it| it.names.get(name))
        self.binding.extend(frame.block.map(|_| at));
        self.binding_in(self.top()).blocks = blocks;
        self.binding_in(self.top()).names.insert(name, v);
        self.binding_in(self.top()).twice.push(first);
        self.groups.get(name).and_then(|g| g.fixity)
        self.groups.get(name).into_iter().flat_map(|g| &g.members)
        self.groups.get(name).map(|g| &g.denotes)
        self.groups.len()
        self.groups.sorted().map(|(s, _)| s.as_str())
        self.groups.sum(|k, _| measure(k))
        self.held_against(name)
        self.imports.denotes(name).is_some() || self.qualifiers.has(&Unmarked::of(name))
        self.join_the_file() || self.open[self.scope()].block.is_some()
        self.joins.pop();
        self.joins.push(match (frame.module, self.joins.last()) {
        self.joins[frame] as usize
        self.kept = false;
        self.means(name).filter(|it| it.own)
        self.means_around(self.open.len(), name, modules)
        self.means_past(name, false)
        self.members = kept;
        self.members(name).filter(|m| m.came == Came::Asked)
        self.members.push(p);
        self.module_past(name, false)
        self.names.push((name, why));
        self.open.len() - 1
        self.open.push(frame);
        self.open[at.unwrap_or(HEADER)]
        self.open[at].lines.qualifiers.get(&Unmarked::of(name))
        self.open[frame].fixities.get(name).map(|(fx, _)| *fx)
        self.pass(&i);
        self.scope() == FILE
        self.scope_of(self.top())
        self.whys(name).next()
        shared.0.extend(new);
        shared.1 |= bound;
        shared.2.extend(hidden);
        Some(frame)
        taken
        tok: TokIx,
        top.fixities.insert(name, (fixity, tok));
        type Block = (bool, Vec<(&'static str, u32, bool)>);
        v: Visible,
        Vec::from_iter((self.passing.sorted()).map(|(name, it)| (name.clone(), it.1.clone())))
        waits
        which: impl Fn(&(TokIx, Takes)) -> bool,
        which: impl Fn(&Pending) -> bool,
        while it.own && (it.at > FILE || matches!(*it.it, Visible::Opened(_))) {
        while self.members.len() > n {
        while self.names.len() > n {
        while self.open.len() > n {
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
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
    #[cfg(test)]
    #[test]
    #[test]
    #[test]
    (denotes, fixity)
    ) -> Option<(GlobalId, Clash)> {
    ) -> Result<(), String> {
    ) -> Vec<(usize, Below<'a>)> {
    ) -> Vec<Pending> {
    ) {
    ) {
    ) {
    // (what a line of the header asks for hides what the prelude brought unasked, also where the line asks `Prim` itself)
    /// (`crate::session::tree::Tree::find_mentioned`), and is told what the path stands for ([`super::Asked::goes_through_a_row`]). With each, the whole path that its line writes, `lib.A.B`
    /// (as a `where` block hides its function and shows it again).
    /// (not an ambiguous set).
    /// [`Self::means`], if the text has bound it.
    /// [`Self::means`], if these are constructors that have the name in the scope of the innermost block.
    /// [`Self::means`], past what the text binds but for the file's declarations, if a line has brought it.
    /// [`Self::scope_of`] the innermost block.
    /// [`Self::spellings`], and those that lines and the prelude bring.
    /// `denotes` was chosen from — so an explicit import's, not the prelude's, when the
    /// `name` is declared in the `mod _` blocks around.
    /// `open` line brought it.
    /// `pub use lib.Far as B`. The loader, which goes by the `mod` lines alone, cannot follow a path that goes down from such a one as it is written
    /// a `use` line that applies nothing: whether it is `pub`, and whether its path is this name
    /// a `use` line, for a module
    /// A line of the block `at` has brought constructors under `name`: they count once.
    /// A module or a block of that name hides all but what the prelude alone has, unless `modules` are passed.
    /// A name under which a line has brought `g`, if it means that here.
    /// A spelling under which the global `g` was imported here, if any (for a message: a name
    /// after the refusal, in that block, nobody can tell which of the two is meant ([`super::Scoper::recovering`]).
    /// ambiguous — an error on use, not on import (spec §3.1). (`import_decl` refuses such pairs
    /// Anything else is refused if the block binds the name already, and the name comes back.
    /// as asked for. `data_type_of`: of a constructor, its own data type ([`DataTypeOf`]).
    /// asked for before it ([`Imports::held_against`]), so the order of two `import` lines decides
    /// at the import, and constructors that clash, [`Imports::clash`]: only a session's own
    /// Bind `name` in the innermost block, which must not bind it yet, without telling the operator
    /// Bind `name` to `v`: an item in the scope of the innermost block, anything else in that block. Constructors overload.
    /// binding of its own block, never one of the same spelling elsewhere).
    /// both are constructors of this data type, and the expected data type alone tells
    /// by an `import` line of the file, one from `Prim` too; or from the session, if `Prim` does
    /// by its number among the named blocks
    /// Call after the vector has grown to `len` entries, whose names `name_at` gives. While an index is
    /// Constructors come under `name` in the block `at`, with `fixity`: the text's `own`, or a line's. From now on those around share the name, if they are of other types and have that fixity, or
    /// constructors of one name apart
    /// declares for the same spelling (a fixity names a binding of its own block).
    /// depths, and declarations, which a module's body binds in the block around it. A wrong answer would resolve a name to another declaration.
    /// Enter the import `i`. Where a line asks for what the prelude brought unasked under the
    /// Every spelling that `is_op` accepts whose imports denote one global or a set of constructors
    /// Every spelling that a block binds, block by block from the outermost, each block's in their order; one that two blocks bind comes twice.
    /// Every spelling under which something was imported, the prelude's unasked ones too.
    /// explicit import is what the spelling denotes (s3 (9): "an imported operator's fixity
    /// first for that name there).
    /// From now on the block `at` takes these names further down.
    /// From now on the name of `i` passes what `i` says.
    /// going outward, that opened at or below its slot; no other block's, whatever it
    /// How many spellings something was imported under.
    /// If the constructor `i`, which a line of the file asks for, cannot share its spelling with an
    /// import that is there already: that import, and why. Were `i` let in, the one imported first
    /// imports can leave one.)
    /// in a text with named blocks, the names of types, each with the tables from which it came and its spelling there
    /// in it at any depth.
    /// in named blocks, what came under the name through which it came, `use T.{T}`: the module stays in sight
    /// index.
    /// innermost), under random openings, bindings in the innermost block, closings down to random
    /// is the import's")
    /// Its members have changed: what `spelling` denotes is worked out again.
    /// Keep no index of the vector's `len` things any more.
    /// kept, only the last entry may be new to it; otherwise the index is built from all of them once
    /// named block hides no block.
    /// none beside the text's own; else they stay hidden. A fixity that is never read counts only for a line that `applies` a module.
    /// not define it. Each line's import is checked against those of its spelling that were
    /// nothing
    /// per block: the nearest block, itself or one around it, that is not the body of a `module _`: what is declared there is bound in it
    /// Pop the innermost block: its names leave scope and its fixities stop applying.
    /// prelude brought unasked yields to any line, one that asks `Prim` itself too.
    /// prelude exports `Id`); constructors of one spelling overload; anything else twice is
    /// Record a fixity declared in the innermost block (the caller has checked it is the
    /// record field), bound in slot `level`: the one ITS block declares — the first frame,
    /// same spelling (`import Prim using (Dec)`), that is one import, which from now on counts
    /// session imports it twice; `import_decl` enters an export once)
    /// so, or one of the constructors from further out that share the name
    /// spelling hides it
    /// Take out the last place of `name`, which must be `at`.
    /// Take out the members `which` holds for, the others keeping their order.
    /// Takes `which` out of what takes `name` further down, each with its block.
    /// that will share it does not count. What the file declares counts inside named blocks, and where the prelude has the name.
    /// The block `at`, which is about to get something.
    /// The block in which the declarations of the block `frame` are bound.
    /// The block whose fixity holds for `name`, which is bound in `at`: the innermost `mod _` block in which it was declared, while that is open.
    /// The blocks answer as a plain model of them does (a list of names for each block, asked from the
    /// The blocks from the innermost to its scope: what they have stands beside what is declared here.
    /// The blocks that have something, from the innermost.
    /// the blocks that have something, outermost first
    /// The constructors that have `name` around the block `at`, unless they are the prelude's, or a named block between declares the name further down.
    /// the data type of each constructor that is declared here or that a line brings
    /// the earlier one came with this other fixity, and an operator is read with only one
    /// The first declaration of each definition that an open block declares twice.
    /// The fixity block `frame` declares for a name declared in that block (a fixity names a
    /// The fixity for an operator-named local that may carry one (a module parameter, a
    /// the fixity in scope for the spelling: the one that came with the first of the imports
    /// The fixity of `name`, which means `it`.
    /// the fixity that it brought
    /// The fixity that the import of `global` under `name` brought, if it brought one.
    /// The hidden names' index lists what comparing a name with every entry finds, in the same order.
    /// The imports under `name` that a line's import under that name is checked against: those that were asked for. What the
    /// The imports under `name`, in order (none if nothing was imported).
    /// the imports under this spelling, in the order they came (one global twice only if the
    /// The innermost block has declared a name that means `first` already, and that declaration was refused. Of a use written
    /// The innermost block is opened again: its constructors share their names with those that have come since.
    /// The least of them for `module`.
    /// the lines that [`super::Scoper::late_line`] has read, each with the table of the module that it takes from
    /// The members named `name`, outermost first.
    /// The members' index lists what comparing a name with every member finds, in the same order,
    /// The module or block that `name` means, and in which block. An item hides what is further out, but for [`Lines::itself`]; and a line that stands in no
    /// the names for modules, each one name: `X` after `use lib.X`, `Y` after `use lib.X as Y`, a named block that has ended, and `Prim` in the header's
    /// the names of definitions marked `pattern`
    /// the names of the lines that apply a module: these hide the prelude's too, and outside named blocks instances
    /// The names that lines give to modules here, and those of the blocks that have ended, in their order; also those that the text's own names hide.
    /// the names that pass levels, each with its item; a name that a host lends too
    /// The names that pass levels, in their order.
    /// The places of `name`; `None` while no index is kept.
    /// The prelude's operators that no line of the file hides, or asks for under whatever name.
    /// The qualifiers whose line comes to its module through a row of another module, `use lib.A.B as Q` where `lib.A` says
    /// the rows among them that denote modules
    /// the rows that they made, as the modules below and, if `pub`, all others are to see them
    /// The same by the blocks around the block `from`.
    /// the same of one that applies a module
    /// The spellings of items that have members under which a module stands too, each with its item and the place of the word that made it so.
    /// The spellings that a line of the file asked for and that denote one global alone, in the order of the spellings.
    /// The spellings that a line of the file asked for, whatever they denote, in their order.
    /// The sum of `measure` over the spellings that something was imported under.
    /// The table for which `name` is one of them.
    /// The vector's last thing, `name`, has gone; `len` are left, whose names `name_at` gives.
    /// there are more than [`SHORT`].
    /// unasked one, as a declaration would (a `using (… as Id)` is usable although the
    /// under random pushes, truncations, and removals from the middle that are put back at the end
    /// What `name` denotes unqualified by import, if anything was imported under it.
    /// What `name` means as an item: what the nearest block has that has one. A name further down does not count here ([`Self::below`]).
    /// What `name` passes where it means `g`.
    /// What `name` passes where it means `g`. (What a host lends is bound as the text's own.)
    /// what a line brings
    /// What takes `name` further down, nearer than any block that has it, so that it is refused here, and in which block. A constructor
    /// What the lines of each block have brought, from the header's on.
    /// What the module itself has declared under `name` so far, at its top or in a `module _` block. A name that an `open` line brought does not count.
    /// What the operator index counts of it.
    /// what the spelling denotes unqualified: what a line asks for beats the prelude's
    /// What those bind `name` to.
    /// Whether `these` have the constructor `it`, or another of its data type, which could not tell the two apart.
    /// Whether a named block around has `name`, now or further down, but for [`Lines::itself`]: then it hides a child.
    /// Whether the innermost binding of `name` in a block is a declaration of the module itself ([`Self::of_the_module`]): no nearer block binds it, a `where` block or a record's body, and no
    /// Whether the innermost block's names are rows of a table: the file's, or a named block's.
    /// Whether what has `name` is not the prelude's: it is the text's `own`, or a line has asked for it.
    /// Whether what is declared in the innermost block is bound in the file's own: it is that block, or a module's body
    /// Whether, as the block number `at`, it has a module or a block under `name` that hides the items further out. A block of the file's stands beside the header's.
    /// Why `name` is hidden, if it is: by the outermost entry of that spelling.
    /// Why `name` is hidden: the reasons of the entries of that spelling, outermost first.
    /// With `own`, what the text binds is passed.
    /// With it: whether such a block that is still open declares it.
    /// with the prelude: it is `Prim`'s, and no line of the file asked for it. What a line brings under its
    /// would be the one meant, or give the fixity. It is checked against [`Imports::held_against`].
    /// written as exported but imported `as` another).
    Alias,
    Applied(bool, bool),
    Asked,
    atoms::begins_with_a_hole(name) || atoms::ends_with_a_hole(name)
    binding: Vec<u32>,
    Block(usize),
    const NAMES: [&str; 6] = ["x", "y", "f", "◌+◌", "xs", "n"];
    Constructor,
    Declaration,
    denotes: Visible,
    Fixity(Option<Fixity>),
    fixity: Option<Fixity>,
    fn binding_in(&mut self, at: usize) -> &mut Frame<'a> {
    fn denotes_operator(&self) -> bool {
    fn deref(&self) -> &[(String, Hidden)] {
    fn deref(&self) -> &[Frame<'a>] {
    fn deref(&self) -> &[Pending] {
    fn dropped<'n>(&mut self, len: usize, name_at: impl Fn(usize) -> &'n str) {
    fn enter(&mut self, name: &str, at: usize) {
    fn grown<'n>(&mut self, len: usize, name_at: impl Fn(usize) -> &'n str) {
    fn has_one_of_its_type(&self, these: &Visible, it: GlobalId) -> bool {
    fn leave(&mut self, name: &str, at: usize) {
    fn means_around(&self, from: usize, name: &str, modules: bool) -> Option<Meant<'_>> {
    fn places(&self, name: &str) -> Option<&[u32]> {
    fn random() -> impl FnMut(usize) -> usize {
    fn settle(&mut self, spelling: &str, data_type_of: DataTypeOf<'_>, ops: &mut OpIndex) {
    fn shrunk<'n>(&mut self, name: &str, len: usize, name_at: impl Fn(usize) -> &'n str) {
    fn the_blocks_agree_with_a_model_that_asks_each_block() {
    fn the_hidden_names_index_agrees_with_comparing_every_entry() {
    fn the_members_index_agrees_with_comparing_every_member() {
    groups: TextMap<String, ImportGroup>,
    if hits.iter().any(|m| m.came == Came::Asked) {
    joins: Vec<u32>,
    kept: bool,
    let denotes = match hits.len() {
    let fixity = hits.first().and_then(|m| m.fixity);
    let hits: Vec<GlobalId> = hits.into_iter().map(|m| m.global).collect();
    let is_con = |g: &GlobalId| data_type_of(*g).is_some();
    let mut hits = members.to_vec();
    Line(bool, bool),
    members: Vec<Member>,
    members: Vec<Pending>,
    names: Vec<(String, Hidden)>,
    of: TextMap<String, Vec<u32>>,
    OneType(GlobalId),
    Open,
    open: Vec<Frame<'a>>,
    passing: TextMap<String, (GlobalId, Passes)>,
    places: Places,
    places: Places,
    pub(super) at: usize,
    pub(super) bound: bool,
    pub(super) came: Came,
    pub(super) fixity: Option<Fixity>,
    pub(super) fn a_table_has(&self, name: &str) -> bool {
    pub(super) fn all_spellings(&self) -> impl Iterator<Item = &str> {
    pub(super) fn asked(&self) -> impl Iterator<Item = &str> {
    pub(super) fn asked_alone(&self) -> Vec<(String, GlobalId)> {
    pub(super) fn below(&self, name: &str) -> Option<(TokIx, Takes, usize)> {
    pub(super) fn beside(&self) -> impl Iterator<Item = &Frame<'a>> {
    pub(super) fn bind_top(
    pub(super) fn bind_top_untold(&mut self, name: String, v: Visible) {
    pub(super) fn bring(&self, name: &str) -> bool {
    pub(super) fn brought(&self, name: &str) -> Option<Meant<'_>> {
    pub(super) fn clash(
    pub(super) fn constructors(&self, name: &str) -> Option<Meant<'_>> {
    pub(super) fn constructors_around(&self, at: usize, name: &str) -> Option<Meant<'_>> {
    pub(super) fn constructors_came(&mut self, at: usize, name: &str) {
    pub(super) fn cover(&mut self, at: usize, names: Below<'a>) {
    pub(super) fn declare_fixity(
    pub(super) fn declared_twice(&self) -> impl Iterator<Item = GlobalId> {
    pub(super) fn declares(self) -> bool {
    pub(super) fn denotes(&self, name: &str) -> Option<&Visible> {
    pub(super) fn enter(
    pub(super) fn extend(&mut self, ps: Vec<Pending>, ops: &mut OpIndex) {
    pub(super) fn fixity(&self, frame: usize, name: &str) -> Option<Fixity> {
    pub(super) fn fixity(&self, name: &str) -> Option<Fixity> {
    pub(super) fn fixity_brought(&self, name: &str, global: GlobalId) -> Option<Fixity> {
    pub(super) fn fixity_of(&self, it: &Meant<'_>, name: &str) -> Option<Fixity> {
    pub(super) fn has_a_module(&self, at: usize, name: &str) -> bool {
    pub(super) fn held_against(&self, name: &str) -> impl Iterator<Item = &Member> + '_ {
    pub(super) fn holder(&self, at: usize, name: &str) -> usize {
    pub(super) fn innermost(&self, name: &str) -> Option<Meant<'_>> {
    pub(super) fn is_asked_for(&self, name: &str, own: bool) -> bool {
    pub(super) fn is_declared_in_the_sections(&mut self, name: &str) {
    pub(super) fn join_a_table(&self) -> bool {
    pub(super) fn join_the_file(&self) -> bool {
    pub(super) fn joining<'s>(&'s self, name: &str) -> impl Iterator<Item = &'s Visible> {
    pub(super) fn len(&self) -> usize {
    pub(super) fn lines(&self) -> impl DoubleEndedIterator<Item = &Lines<'a>> + Clone {
    pub(super) fn lines_mut(&mut self, at: usize) -> &mut Lines<'a> {
    pub(super) fn local_fixity(&self, name: &str, level: usize) -> Option<Fixity> {
    pub(super) fn means(&self, name: &str) -> Option<Meant<'_>> {
    pub(super) fn means_past(&self, name: &str, modules: bool) -> Option<Meant<'_>> {
    pub(super) fn members(&self, name: &str) -> impl Iterator<Item = &Member> + '_ {
    pub(super) fn module(&self, name: &str) -> Option<(usize, Module)> {
    pub(super) fn module_past(&self, name: &str, own: bool) -> Option<(usize, Module)> {
    pub(super) fn name_the_blocks(&mut self, blocks: TextMap<&'a str, usize>) {
    pub(super) fn named<'s>(&'s self, name: &str) -> impl DoubleEndedIterator<Item = &'s Pending> {
    pub(super) fn nearest_is_of_the_module(&self, name: &str) -> bool {
    pub(super) fn note_declared_twice(&mut self, first: GlobalId) {
    pub(super) fn of_the_module(&self, name: &str) -> Option<(bool, &Visible)> {
    pub(super) fn operators(&self) -> impl Iterator<Item = &str> {
    pub(super) fn operators(&self, is_op: impl Fn(&str) -> bool) -> impl Iterator<Item = &str> {
    pub(super) fn outward(&self) -> impl Iterator<Item = (usize, &Frame<'a>)> + Clone {
    pub(super) fn pass(&mut self, i: &Import) {
    pub(super) fn passes(&self, name: &str, g: GlobalId) -> Passes {
    pub(super) fn passes(&self, name: &str, g: GlobalId) -> Passes {
    pub(super) fn passing(&self) -> Vec<(String, Passes)> {
    pub(super) fn pop(&mut self, ops: &mut OpIndex) -> Option<Frame<'a>> {
    pub(super) fn push(&mut self, frame: Frame<'a>, ops: &mut OpIndex) {
    pub(super) fn push(&mut self, name: String, why: Hidden) {
    pub(super) fn push(&mut self, p: Pending, ops: &mut OpIndex) {
    pub(super) fn qualifier(&self, name: &str) -> Option<&Arc<ModuleExports>> {
    pub(super) fn qualifier_of(&self, module: &str) -> Option<(&str, &Arc<ModuleExports>)> {
    pub(super) fn qualifiers(&self) -> Vec<(&str, &Arc<ModuleExports>)> {
    pub(super) fn remove_if(
    pub(super) fn scope(&self) -> usize {
    pub(super) fn scope_of(&self, frame: usize) -> usize {
    pub(super) fn share(
    pub(super) fn share_again(&mut self, ops: &mut OpIndex) {
    pub(super) fn spelling_of(&self, g: GlobalId) -> Option<&str> {
    pub(super) fn spelling_of(&self, g: GlobalId) -> Option<&str> {
    pub(super) fn spellings(&self) -> impl Iterator<Item = &str> {
    pub(super) fn spellings(&self) -> impl Iterator<Item = &str> {
    pub(super) fn sum(&self, measure: impl Fn(&str) -> usize) -> usize {
    pub(super) fn top(&self) -> usize {
    pub(super) fn truncate(&mut self, n: usize) {
    pub(super) fn truncate(&mut self, n: usize, ops: &mut OpIndex) {
    pub(super) fn truncate(&mut self, n: usize, ops: &mut OpIndex) {
    pub(super) fn unasked_operators(&self) -> Vec<(String, GlobalId)> {
    pub(super) fn uncover(
    pub(super) fn why(&self, name: &str) -> Option<Hidden> {
    pub(super) fn whys(&self, name: &str) -> impl Iterator<Item = Hidden> {
    pub(super) global: GlobalId,
    pub(super) hide: Vec<String>,
    pub(super) imports: Imports,
    pub(super) it: Cow<'s, Visible>,
    pub(super) itself: TextSet<String>,
    pub(super) marked: Vec<(String, GlobalId)>,
    pub(super) own: bool,
    pub(super) qualifiers: NamedTables,
    pub(super) read: Vec<(&'a UseDecl, Arc<ModuleExports>)>,
    pub(super) shared: TextMap<String, (GlobalId, Span)>,
    pub(super) sorts: crate::hash::Map<GlobalId, GlobalId>,
    pub(super) through_rows: Vec<(Unmarked<'static>, String)>,
    pub(super) told: Vec<UsedHere>,
    pub(super) types: TextMap<String, Vec<(Arc<ModuleExports>, String)>>,
    pub(super) used: Vec<Import>,
    pub(super) used_modules: Vec<ModuleRow>,
    Table,
    type Target = [(String, Hidden)];
    type Target = [Frame<'a>];
    type Target = [Pending];
    Unasked,
    use crate::cst::Assoc;
    use super::super::{GlobalId, ModuleId, ResKind};
    use super::{
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
#[cfg(test)]
#[derive(Clone)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy, PartialEq, Eq)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Default)]
#[derive(Default)]
#[derive(Default)]
#[derive(Default)]
#[derive(Default)]
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! hearing of it. The hidden names live here too; they bind nothing, so the index does not hear
//! of them. A module of its own, as `locals` is, so that this holds by construction.
//! scoped, the imports — each read as a slice or by name and changed only through methods that
//! take the operator index, so that no binding can enter or leave the scope without the index
//! The scope's other name-binding layers — block frames, the pending members of the group being
/// [`ImportGroup`].
/// An index from each name to the positions in a vector where it occurs, in increasing order. It is
/// blocks opened around a term and still empty cost it nothing.
/// Each use of a name that no binder has taken is checked against this list, so a long list keeps an
/// How a name came to be visible unqualified.
/// How two constructors imported under one spelling clash ([`Imports::clash`]).
/// If the global is a constructor, its own data type. Whoever enters an import says how that is looked up: for what a `use` line brings, with
/// index by name ([`Places`]).
/// index from each spelling to the members that have it ([`Places`]).
/// kept only while the vector is longer than [`SHORT`], so the short vectors of ordinary text pay
/// list keeps no index.
/// no mark ([`super::Said::data_type_of`]); for a name that the session lends, by a look that leaves one.
/// nothing for it. A name's entry stays, empty, after its last position goes.
/// One import under a spelling.
/// settled when an import is added, not on every lookup.
/// spelling as a lookup sees them: what each spelling denotes, and with which fixity, is
/// The block frames, innermost last. A lookup asks only the blocks that bind something, so that
/// The frame of the file's own names. With the header's it makes the file's table.
/// The frame of what the prelude, the session and the header's lines bring.
/// The members of the group being scoped, not admitted yet, innermost last. A long group has an
/// The names that a block takes, each with its places.
/// The names that cannot be used where the scope checker stands, innermost last, each with the reason.
/// The names the session and the file's `import`s made visible unqualified, grouped by
/// Up to this many entries, comparing a name with each entry is faster than hashing it, so such a
/// What a name means as an item: in which block, and whether the text has bound it there and no line.
/// What a name means before a dot.
/// What takes a name further down in a block.
/// What the `use` lines of one block have brought.
/// What the imports of one spelling denote, and with which fixity, by the rules on
/// Whether a fixity of `name` is ever read.
const SHORT: usize = 8;
fn resolve(members: &[Member], data_type_of: DataTypeOf<'_>) -> (Visible, Option<Fixity>) {
impl Frame<'_> {
impl Hiddens {
impl ImportGroup {
impl Imports {
impl Lines<'_> {
impl Pendings {
impl Places {
impl std::ops::Deref for Hiddens {
impl std::ops::Deref for Pendings {
impl Takes {
impl<'a> Frames<'a> {
impl<'a> std::ops::Deref for Frames<'a> {
mod tests {
pub(super) const FILE: usize = 1;
pub(super) const HEADER: usize = 0;
pub(super) enum Came {
pub(super) enum Clash {
pub(super) enum Module {
pub(super) enum Takes {
pub(super) fn takes_a_fixity(name: &str) -> bool {
pub(super) struct Frames<'a> {
pub(super) struct Hiddens {
pub(super) struct Imports {
pub(super) struct Lines<'a> {
pub(super) struct Meant<'s> {
pub(super) struct Member {
pub(super) struct Pendings {
pub(super) type Below<'a> = TextMap<&'a str, Vec<(TokIx, Takes)>>;
pub(super) type DataTypeOf<'f> = &'f dyn Fn(GlobalId) -> Option<GlobalId>;
struct ImportGroup {
struct Places {
use antt_text::atoms::{self, Unmarked};
use crate::cst::UseDecl;
use crate::fixity::is_operator_name;
use std::borrow::Cow;
use std::sync::Arc;
use super::late_lines::UsedHere;
use super::optable::{Layer, OpIndex};
use super::{Fixity, Frame, GlobalId, Hidden, Import, Passes, Pending, TextMap, TextSet};
use super::{ModuleExports, ModuleId, ModuleRow, NamedTables, Span, TokIx, Visible};
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
