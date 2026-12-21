













































                        .for_each(|it| _ = self.records.insert(it.0, it.1));
                        false => it,
                        fields.push(label);
                        m.deeper();
                        self.records.insert(at, within);
                        self.shown.insert(at, *self.shown.get(&v).unwrap_or(&v));
                        t = on;
                        tc.m.parts(tc.m.part(x, 0)).iter().rev().collect()
                        true => self.by_its_text(tc, v).unwrap_or(it),
                    (fields.iter().filter_map(within))
                    (self.todo).extend([(dom, Val::NONE, d), (cod, Val::NONE, d + 1)]);
                    // (a partial element must not be computed without its face)
                    _ => None,
                    _ => tc.m.parts(x).iter().rev().collect(),
                    _ if opens => vec![tc.m.open(x)],
                    break;
                    fields.push(Name(tc.m.aux(v).checked_sub(1)?));
                    if let Some(within) = self.within {
                    if v.stuck() {
                    Kind::Delay if tc.m.part(x, 0).tag() == Tag::Cell => {
                    let (v, at) = (m.open(v), m.app(v, x));
                    let cases = tc.m.elim_whole(frame, 0);
                    let cod = m.pi_cod(v, x);
                    let mut t = tc.m.text_in(v);
                    let within = |x| Some((x, self.within? + 1));
                    None => self.names_the_root(tc, v),
                    return match as_written {
                    return self.fields(tc, ty, FIELDS, fields, d);
                    self.arguments(tc, cases, 0, d);
                    self.by_eta(tc, now, ty, d);
                    self.todo.push_back((at, m.pi_cod(ty, x), d + 1));
                    Some(root) => writes(tc, root),
                    tc.m.at_index(tc.m.scope_of(v), tc.m.terms.var(t)?)
                    tc.m.part(v, 0)
                    View::Proj(_, label) => Some(label),
                    while let Node::Proj(on, label) = tc.m.node(t) {
                    }
                    }
                    }
                    }
                    };
                && match self.pattern {
                && self.seen.insert(v)
                (self.todo).extend([(inside, Val::NONE, d + 1), (u, from, d)]);
                (way.iter().skip(1)).for_each(|it| _ = self.naming.insert(it.0, true));
                .or_insert_with(|| data::any_node(terms, t, &mut Set::default(), takes_apart));
                // (a list of entries is held whole)
                _ => false,
                _ => return None,
                _ => self.naming.get(&x).copied(),
                _ => {}
                _ if tc.m.kind(x) == Kind::Link => Some(true),
                _ if x.flags() & OPEN == 0 => Some(false),
                continue;
                continue;
                earlier.push(tc.m.var(d as usize, field));
                false => self.todo.pop_front(),
                fields.truncate(fields.len().saturating_sub(self.within.unwrap_or(0)));
                if let (Entry::Var | Entry::Dim | Entry::Cof, x) = m.variable(d, dom) {
                if let (Entry::Var | Entry::Dim | Entry::Cof, x) = m.variable(d, dom) {
                if let View::Rec(_, fields) = m.view(now) {
                if self.is_all(it) {
                if self.is_all(it) {
                if self.tells(tc, ty, d) {
                it |= self.by_types(tc, x);
                it |= self.names(tc, x);
                let (inside, from) = (m.app(line, i), m.app(line, r));
                let (m, i) = (&mut *tc.m, Val::dim(d));
                let [r, line, u] = [0, 2, 3].map(|k| m.part(head, k));
                let [ty, cap] = [2, 3].map(|k| tc.m.part(head, k));
                let all = m.parts(head);
                let at = tc.m.con_ref(c).at;
                let cod = m.pi_cod(ty, x);
                let dom = m.force(dom);
                let dom = m.force(dom);
                let dom = m.pi_dom(ty);
                let dom = m.pi_dom(v);
                let field = tc.m.entry_type(ty, FIELDS, k, |_, j| earlier[j]);
                let from = m.tcoe_type(all.get(0), all.get(0), all.get(2), all.from(4));
                let from = self.todo.len();
                let its = tc.m.along(f, args.to(k), true);
                let its = tc.m.entry_type(ty, which, k, |_, j| all.get(j));
                let label = |&it: &Val| match m.view(it) {
                let moves = |tc: &mut Tc| tc.undetermined(ty) || !stays_stuck(tc, ty);
                let mut fields = Vec::from_iter(frames.iter().rev().map_while(label));
                let now = m.force(v);
                let opens = matches!(tc.m.view(x), View::Lazy) && (x.meta() || tc.m.was_asked(x));
                let params = tc.m.con_of(c).1.params.len();
                let parts = match tc.m.kind(x) {
                let written = writes(tc, root.depth, it.0, MOST);
                met += 1;
                None => todo.extend(tc.m.terms.kids(t).map(|it| (it.0, under + it.1))),
                return true;
                return ty.stuck() && !(self.pattern.is_some() && moves(tc));
                return;
                return;
                return;
                scan.go_on(tc, 1);
                scan.go_on(tc, written);
                self.arguments(tc, v, params, d);
                self.fields(tc, ty, at, fields, d);
                self.naming.insert(*of, false);
                self.note(l, fields);
                self.one(tc, v, ty, d);
                self.tells(tc, cod, d + 1)
                self.tells(tc, field, d)
                self.todo.extend([(ty, Val::NONE, d), (cap, ty, d)]);
                self.todo.extend(its.some().map(|its| (x, its, d)));
                self.todo.make_contiguous()[from..].reverse();
                self.todo.push_back((all.get(3), from, d));
                self.todo.push_back((x, its, d));
                Some(named) => it |= named,
                tc.m.holds_beside(BYTES);
                tc.m.holds_beside(BYTES);
                tc.m.run_of(&[tc.m.cell(v)])
                tc.spend(met.is_multiple_of(8).into());
                todo.extend(tc.m.parts(tc.m.part(v, 0)).iter())
                true => self.todo.pop_back(),
                View::App(..) => self.arguments(tc, frame, 0, d),
                View::Elim(..) => {
                View::ExtApp(_, dims) => dims.iter().any(|i| self.is_unknown(tc, i)),
                View::Kan(_) => self.is_unknown(tc, head),
                View::Lazy if !tc.m.is_put_off(v) => tc.m.cell(v).some()?,
                View::Lazy if tc.m.kind(v) == Kind::Put => {
                View::Lazy if tc.reads_texts => {
                View::Proj(on, label) => (fields.push(label), on).1,
                View::Var(l) => return Some((l, Vec::from_iter(fields.into_iter().rev()))),
                View::Var(l) => Some(l < self.root),
                way.pop();
                way.push((x, parts));
                }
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
            !scan.found.is_empty()
            && !self.is_all(it)
            && *(self.texts.entry(t))
            && let Node::Proj(on, label) = tc.m.node(t)
            && let Some((v, ty, d)) = match self.found.is_empty() {
            (0..count).zip(d..).any(|(k, d)| {
            ..Needs::default()
            ..Needs::default()
            .then_some(())?;
            // (a partial element must not be computed without its face)
            // (if any two elements of an empty type convert, they need not name the same variables)
            _ => false,
            _ => it,
            _ => parts,
            _ => todo.extend(tc.m.parts(v).iter()),
            _ => todo.extend(tc.m.terms.kids(t).map(|it| (it.0, under + it.1))),
            _ => {
            _ => {}
            _ => {}
            _ => {}
            _ => {}
            _ if !tc.m.reads_empty_types => Needs::default(),
            _ if now != v => tc.m.run_of(&[now]),
            _ if self.pattern.is_some() => return,
            _ if skips => {}
            _ if tc.m.kind(v) == Kind::Delay && tc.m.part(v, 0).tag() == Tag::Cell => {
            _ if tc.m.kind(v) == Kind::Link => parts.to(2),
            _ if tc.m.kind(v) == Kind::Link => {}
            _ if tc.m.terms.loose(t) <= under || !seen.insert((t, under)) => {}
            _ if v.neutral() => self.spine(tc, v, d),
            class != Entry::Proof && {
            closed_alone,
            continue;
            false => named,
            fields.clear();
            for x in parts.iter().filter(|x| (x.flags() & OPEN != 0) == open) {
            for x in self.parts(tc, v).iter() {
            found: Vec::new(),
            frames.push(head);
            head = tc.m.force(tc.m.part(head, 0));
            if known == Some(true) {
            if known.is_none() {
            if moves {
            if tc.m.terms.loose(t) <= under || !seen.insert((t, under)) {
            if v.flags() & OPEN != 0
            if x.flags() & OPEN != 0 {
            if x.flags() & OPEN != 0 {
            it = self.names(tc, v) | self.of_a_type(tc, ty);
            kind if kind.is_closure() && as_written => it | self.applies(tc, tc.m.text_in(v)),
            Kind::ExtApp | Kind::OutS if as_written => it | APPLIES,
            let (class, x) = m.variable(d, dom);
            let (mut earlier, count) = (Vec::new(), m.tele(ty, FIELDS).len());
            let all = self.all();
            let all = self.all();
            let dom = m.force(dom);
            let dom = m.pi_dom(ty);
            let field = m.proj(v, label);
            let known = match tc.m.view(x) {
            let moves = match tc.m.view(head) {
            let mut scan = Scan::new(self.root, it, None);
            let Some(x) = parts.pop().map(|x| tc.m.peek(x)) else {
            let ty = tc.m.type_of(v);
            let writes = |tc: &mut Tc, root| !v.meta() || writes_a_variable(tc, root, v, d);
            m.deeper();
            match self.projected(tc, at, t, under) {
            match tc.m.view(frame) {
            more.push(label);
            naming: Map::default(),
            needed: scan.found,
            needed: scan.found,
            Node::Blank(_) => {}
            Node::Var(_) => return true,
            None => Needs::of_a_term(tc, root, it),
            on = m.open(below);
            Part::Form(name, _) if *name == from => *name = to,
            pattern,
            read: Set::default(),
            records: Map::from_iter([(a, 0)]),
            return 0;
            return 0;
            return false;
            return false;
            return known.clone();
            return known;
            return known;
            return known;
            return self.all();
            return self.all();
            return self.is_all(named);
            return self.met_by(path);
            return Some(self.names(tc, x));
            return true;
            return true;
            return;
            root,
            root: root.depth,
            root: root.depth,
            scan.up_to_the_first(tc);
            seen: Set::default(),
            self.formed(tc, v, ty, d);
            self.found.push((level, fields));
            self.memos().by_types.insert(v, all);
            self.memos().holding.insert(v);
            self.memos().names.insert(v, all);
            self.shown.insert(field, written);
            self.todo.push_back((field, m.field_type(ty, v, k), d));
            shown: Map::default(),
            Some(_) => Needs::of_a_pattern(tc, root, it),
            t = on;
            tc.m.deeper();
            tc.m.deeper();
            tc.m.holds_beside(BYTES);
            tc.m.meter.walk(1);
            tc.m.open(v);
            tc.spend(1);
            tc.spend(1);
            tc.to_spare_work(A_LOOK, |tc| {
            tc.to_spare_work(A_LOOK, |tc| {
            todo: VecDeque::from([(a, ty, root)]),
            told: Map::default(),
            true => named | self.by_types(tc, ty),
            Ty::Of(ty) => !self.is_closed(ty),
            Ty::Of(ty) => self.of_a_type(tc, ty),
            Ty::Type => 0,
            Ty::Type => false,
            Ty::Unknown => return true,
            Ty::Unknown => true,
            v = match tc.m.view(v) {
            View::Blank(..) => Run::EMPTY,
            View::Blank(..) => {}
            View::Con(c, _) => !tc.builds(c, ty),
            View::Con(c, fields) => {
            View::Data(..) | View::Record(..) => self.arguments(tc, v, 0, d),
            View::Kan(Kind::StuckCoe) if self.pattern.is_none() => {
            View::Kan(Kind::StuckHCom) if self.pattern.is_none() => {
            View::Kan(Kind::StuckTCoe) if self.pattern.is_none() => {
            View::Lazy => todo.push(tc.m.open(v)),
            View::Lazy if v.flags() & OPEN != 0 && tc.m.cell(v) != Val::NONE => {
            View::Nothing | View::Type(_) => return self.formed(tc, v, Val::NONE, d),
            View::PathCon(..) => self.is_unknown(tc, v),
            View::PathCon(c, ..) => {
            View::Pi(..) => {
            View::Pi(..) => {
            View::Pi(..) | View::RecTy(..) | View::Record(..) => {}
            View::RecTy(..) | View::Record(..) => {
            View::Rigid(..) => self.arguments(tc, head, 0, d),
            View::Type(_) | View::Data(..) => return true,
            View::Var(l) => found += usize::from(l < root),
            View::Var(l) if l < d => {}
            View::Var(l) if l < self.root => {
            within.map(|it| self.records.insert(field, it));
            within: None,
            {
            |tc: &Tc| matches!(tc.m.node(tc.m.text_in(v)), Node::ExtApp(..) | Node::OutS(_));
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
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
            };
        &mut self.memos[usize::from(self.whole)]
        (!tc.m.terms.hole(t)).then_some(())?;
        (1 << self.needed.len()) - 1
        (self.needed.iter().zip(0..)).fold(0, |all, (it, k)| all | u64::from(meets(it)) << k)
        (tc.reads_texts && tc.m.kind(v) == Kind::Thunk && self.needed.iter().any(fields))
        *self.shows.entry(it).or_insert_with(|| {
        // (a blank's solution may hold the list in which the blank stands: this ends the loop)
        // (a field of a variable's field makes its run of fields longer by the one that the record takes off)
        // (an end of a path is cheap to find, and names less than the path's type)
        // (over a root with no variable of the cube, a face takes no variable from the term)
        _ => false,
        applied &= tc.m.kind(v) == Kind::App;
        APPLIES * u64::from(is)
        false
        fields.extend(more.into_iter().rev());
        for &frame in frames.iter().rev() {
        for (k, &label) in m.terms.labels(m.labels(ty)).iter().enumerate() {
        for (k, x) in all.iter().enumerate() {
        for (k, x) in args.iter().enumerate().skip(from) {
        for open in [true, false] {
        if !(closed_alone || scan.todo.is_empty()) {
        if !self.closed_alone || self.needed.is_empty() {
        if !self.found.is_empty() {
        if !self.holds(tc, v, ty) {
        if !self.read.insert(v) || self.pattern.is_some() && !stays_stuck(tc, v) {
        if let Some(&known) = self.memos().by_types.get(&v) {
        if let Some(&known) = self.memos().names.get(&v) {
        if let Some(&known) = self.told.get(&ty) {
        if let Some((_, known)) = (tc.ways.needs.0.as_ref()).filter(|it| it.0 == key) {
        if let Some(path) = self.path(tc, v) {
        if self.closed_alone && v.flags() & ATOMS != 0 {
        if self.closed_alone {
        if self.found.iter().all(|it| it.0 != level) {
        if self.is_all(named) {
        if self.is_all(named) || named & APPLIES == 0 {
        if self.is_closed(v) && !tells {
        if self.needed.is_empty() || self.memos().holding.contains(&v) {
        if self.tells(tc, ty, d) {
        if tc.m.cube_levels(root).next().is_none() {
        if tc.m.kind(v) == Kind::Moved || tc.m.kind(v) == Kind::Thunk && takes_apart(tc) {
        if v.flags() & OPEN == 0 {
        if v.flags() & OPEN == 0 || !seen.insert(v) {
        if v.meta() {
        if v.meta() {
        if v.stuck() && self.path(tc, v).is_some() {
        if v.tag() != Tag::Cell {
        if v.tag() <= Tag::Lit {
        is
        it
        it
        let (f, args) = tc.m.function(v);
        let (mut frames, mut head) = (Vec::new(), v);
        let (mut it, mut todo, mut seen) = (self.applies(tc, t), vec![(t, 0)], Set::default());
        let (mut way, mut met) = (vec![(Val::NONE, vec![v])], 0_u64);
        let (now, parts) = (tc.m.peek(v), tc.m.parts(v));
        let (root, it) = (search.root, (search.target.a, search.target.ty));
        let (t, at) = (tc.m.text_in(v), tc.m.scope_of(v));
        let along = |it: &Path| self.whole || it.1.iter().zip(&fields).all(|(a, b)| a == b);
        let as_written = parts.same(tc.m.parts(v));
        let closed_alone = tc.m.cube_levels(root).next().is_some();
        let fields = |it: &Path| !it.1.is_empty();
        let how = [search.pattern.is_some(), tc.reads_texts];
        let is = if ty.tag() == Tag::Pi {
        let is = terms.flags(t) & DIM != 0
        let it = self.names_anew(tc, v);
        let key = (it.0, it.1, root, tc.m.moves(), how);
        let m = &mut *tc.m;
        let m = &mut *tc.m;
        let m = &mut *tc.m;
        let m = &mut *tc.m;
        let m = &mut *tc.m;
        let m = &mut *tc.m;
        let meets = |it: &Path| it.0 == level && along(it);
        let more = match ty {
        let more = more | self.by_types(tc, v);
        let mut fields = Vec::new();
        let mut it = 0;
        let mut it = 0;
        let mut more = Vec::new();
        let mut on = v;
        let mut scan = Scan::new(root.depth, it, None);
        let mut scan = Scan::new(root.depth, it, Some(root));
        let named = self.names(tc, now);
        let named = self.names(tc, ty);
        let named = self.names(tc, v);
        let new = Rc::new(RefCell::new(match search.pattern {
        let now = tc.fold(v);
        let parts = self.parts(tc, v);
        let rename = |tc: &mut Tc, from, to| match &mut tc.doing {
        let skips = match tc.m.view(v) {
        let Some((level, mut fields)) = self.path(tc, x) else {
        let takes_apart =
        let takes_apart = |it: Node| matches!(it, Node::ExtApp(..) | Node::OutS(_));
        let tells = match ty {
        let terms = tc.m.terms;
        let ty = m.force(ty);
        let ty = tc.m.force(ty);
        let v = *self.shown.get(&v).unwrap_or(&v);
        let v = tc.m.force(v);
        let v = tc.m.peek(v);
        let within = (self.within).map(|it| it + usize::from(on.tag() != Tag::Var));
        let written = *self.shown.get(&v).unwrap_or(&v);
        let x = tc.m.at_index(at, tc.m.terms.var(t)?.checked_sub(under)?);
        loop {
        m.deeper();
        match !self.is_all(named) && named & APPLIES != 0 {
        match m.view(head) {
        match m.view(ty) {
        match m.view(ty) {
        match m.view(v) {
        match tc.m.kind(v) {
        match tc.m.node(t) {
        match tc.m.view(v) {
        match tc.m.view(v) {
        met += 1;
        Needs {
        Needs {
        new
        rename(tc, "rw", "rw-reading");
        rename(tc, "rw-reading", "rw");
        return true;
        Scan {
        scan.up_to_the_first(tc);
        self.all() & !named == 0
        self.go_on(tc, 1);
        self.holds(tc, now, ty)
        self.is_all(named | more)
        self.looks_at(tc, v, ty)
        self.looks_at(tc, v, Ty::Unknown)
        self.memos().by_types.insert(v, it);
        self.memos().names.insert(v, it);
        self.pattern.is_some() && (v.meta() || tc.names_a_rigid(v))
        self.told.insert(ty, is);
        self.whole = false;
        self.whole = self.needed.iter().any(|it| !it.1.is_empty());
        self.within = self.records.get(&v).copied();
        Some(it)
        Some(self.met_by((level, fields)))
        tc.m.holds_beside(BYTES);
        tc.m.holds_beside(BYTES);
        tc.m.meter.probe();
        tc.m.meter.probe();
        tc.m.meter.probe();
        tc.m.meter.probe();
        tc.m.meter.probe();
        tc.m.meter.walk(1);
        tc.m.meter.walk(1);
        tc.spend(1);
        tc.spend(met.is_multiple_of(8).into());
        tc.ways.needs.0 = Some((key, new.clone()));
        v = tc.m.force(tc.m.part(v, 0));
        v.flags() & OPEN == 0 && !(self.closed_alone && v.flags() & ATOMS != 0)
        View::Rigid(..) => applied,
        View::Var(_) => true,
        while let Some((of, parts)) = way.last_mut() {
        while let Some((t, under)) = todo.pop()
        while let View::Proj(below, _) = m.view(on) {
        while self.found.len() < enough
        while tc.m.is_frame(head) {
        while tc.m.terms.tag(t) == tag::PROJ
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
        } else {
        } else {
        })
        }));
        };
        };
        };
        };
        };
        };
    /// `APPLIES` if the text applies a path or uses `out_s`, else 0.
    /// A stuck value: its head, then the arguments of its frames. What η made of a value is read as that value, once.
    /// A value at a type that has no η, or (`ty` is `NONE`) a type.
    /// and at functions and records that lead to such a type.
    /// each application or field that η made of a stuck value, with that value; and the stuck values whose spines have been read
    /// Each variable once; only the first keeps its fields.
    /// False only if no occurrence can lie in `v`. If `v` as it stands may hold one, it is computed up to a folded call and looked at again.
    /// For a closure of an argument whose scope names all needed variables: the mask by its text, which may project other fields. Only with `reads_texts`.
    /// for looks by fields, and by whole variables
    /// for the term and its type under a face: whether it still shows a variable
    /// If the steps run out here, `tc.doing` tells that the term itself was being read.
    /// One value at its type: η at functions and records, else its own form.
    /// One variable at most, and none if the root has a variable of the cube.
    /// Only closed parts are passed by: the root has a variable of the cube, so a face may change the term and take variables from it.
    /// places that name all that is needed, whatever their types
    /// Reads on until `enough` variables are found or nothing is left: from the left up to the first, then what lies near the root first,
    /// so that one large part does not use up the look.
    /// Such records may be the fields of a variable's field, so as many of the last fields do not count.
    /// The arguments of an application or a constant, from number `from` on, at their types.
    /// the depth of the root
    /// The first variable is sought with no bound of its own. The others, unless one is enough, as long as the term writes more, within `A_LOOK` steps.
    /// The mask of all needed variables.
    /// The mask of the needed variables that the value names, with `APPLIES`. That bit is not to be read if all are named.
    /// The mask, if the text is a variable of the scope `at` under any number of projections.
    /// the memo of `applies`
    /// the memo of `names_the_root`
    /// the memo of `tells`
    /// The needed variables that the path names: same level, and one run of fields begins the other.
    /// The parts that stand under nothing but binders and records, with the number of the records; and that of the part in hand.
    /// The path, if the value is a variable under projections. With `reads_texts`, an argument not yet computed is read by its text.
    /// the root, if it has unknowns: what an instance may drop or make equal is left out too
    /// The same for a head with its first frames. Fields are not compared: the frames left out may project others.
    /// The values to look into: a solved blank's solution, a computed cell's value, a list's entries, else the parts. An open blank holds no place.
    /// value, type (`NONE` if the value is a type), depth
    /// variables count whole in the look in hand
    /// was made over a blank stays set when the solution is closed, and such a value may be dear to compute.
    /// What a path's ends or a subtype's prescription in this type may name.
    /// What the value's variables and their types name. A variable in a closure's scope counts whole, since one field's type may name another field.
    /// Whether `v` names all needed variables, counting those of types if it applies a path or `out_s`.
    /// Whether a blank or a rigid variable stands in this part of a pattern, so that an instance may change its form.
    /// Whether a variable of the root stands in the value, with solved blanks read through and no call unfolded. The flag of a value that
    /// Whether elements of the type differ if they name other variables: so at universes, data types and stuck types (but one that an instance may set computing),
    /// Whether parts may still be passed by under a face, where the term and its type have become `it`.
    by_types: Map<Val, u64>,
    closed_alone: bool,
    Cx, DIM, Entry, FIELDS, Kind, Map, Name, Node, Ren, Run, Scope, Set, Tag, Tm, Val, View, data,
    false
    fn all(&self) -> u64 {
    fn applies(&mut self, tc: &mut Tc, t: Tm) -> u64 {
    fn arguments(&mut self, tc: &mut Tc, v: Val, from: usize, d: u32) {
    fn by_eta(&mut self, tc: &mut Tc, v: Val, ty: Val, d: u32) {
    fn by_its_text(&mut self, tc: &mut Tc, v: Val) -> Option<u64> {
    fn by_types(&mut self, tc: &mut Tc, v: Val) -> u64 {
    fn fields(&mut self, tc: &mut Tc, ty: Val, which: u32, all: Run, d: u32) {
    fn formed(&mut self, tc: &mut Tc, v: Val, ty: Val, d: u32) {
    fn go_on(&mut self, tc: &mut Tc, enough: usize) {
    fn holds(&mut self, tc: &mut Tc, v: Val, ty: Ty) -> bool {
    fn is_all(&self, named: u64) -> bool {
    fn is_closed(&self, v: Val) -> bool {
    fn is_unknown(&self, tc: &mut Tc, v: Val) -> bool {
    fn looks_at(&mut self, tc: &mut Tc, v: Val, ty: Ty) -> bool {
    fn memos(&mut self) -> &mut Memos {
    fn met_by(&self, (level, fields): Path) -> u64 {
    fn names(&mut self, tc: &mut Tc, v: Val) -> u64 {
    fn names_anew(&mut self, tc: &mut Tc, v: Val) -> u64 {
    fn names_the_root(&mut self, tc: &mut Tc, v: Val) -> bool {
    fn new(root: u32, (a, ty): (Val, Val), pattern: Option<Cx>) -> Scan {
    fn note(&mut self, level: u32, mut fields: Vec<Name>) {
    fn of_a_pattern(tc: &mut Tc, root: Cx, it: (Val, Val)) -> Needs {
    fn of_a_term(tc: &mut Tc, root: Cx, it: (Val, Val)) -> Needs {
    fn of_a_type(&mut self, tc: &mut Tc, ty: Val) -> u64 {
    fn one(&mut self, tc: &mut Tc, v: Val, ty: Val, d: u32) {
    fn parts<'h>(&self, tc: &mut Tc<'_, 'h>, v: Val) -> Run<'h> {
    fn path(&self, tc: &Tc, mut v: Val) -> Option<Path> {
    fn projected(&mut self, tc: &mut Tc, at: Scope, mut t: Tm, under: u32) -> Option<u64> {
    fn spine(&mut self, tc: &mut Tc, v: Val, d: u32) {
    fn tells(&mut self, tc: &mut Tc, ty: Val, d: u32) -> bool {
    fn up_to_the_first(&mut self, tc: &mut Tc) {
    found
    found: Vec<Path>,
    holding: Set<Val>,
    let (mut applied, mut met) = (true, 0_u64);
    let (mut todo, mut seen) = (vec![(t, d - root.depth)], Set::default());
    let (mut todo, mut seen, mut found) = (vec![a], Set::default(), 0);
    let Ok(t) = tc.m.read_back(&Ren::own(root), v, d) else {
    match tc.m.view(v) {
    memos: [Memos; 2],
    names: Map<Val, u64>,
    naming: Map<Val, bool>,
    needed: Vec<Path>,
    pattern: Option<Cx>,
    pub(crate) fn may_begin(&mut self, tc: &mut Tc, v: Val) -> bool {
    pub(crate) fn may_hold(&mut self, tc: &mut Tc, v: Val, ty: Ty) -> bool {
    pub(crate) fn of(tc: &mut Tc, search: &Search) -> Rc<RefCell<Needs>> {
    pub(crate) fn stand_under(&mut self, tc: &mut Tc, it: (Val, Val)) -> bool {
    read: Set<Val>,
    records: Map<Val, usize>,
    root: u32,
    root: u32,
    seen: Set<Val>,
    shown: Map<Val, Val>,
    shows: Map<(Val, Val), bool>,
    tag,
    texts: Map<Tm, bool>,
    todo: VecDeque<(Val, Val, u32)>,
    told: Map<Val, bool>,
    while let Some((t, under)) = todo.pop() {
    while let Some(v) = todo.pop().filter(|_| found < many) {
    while tc.m.is_frame(v) {
    whole: bool,
    within: Option<usize>,
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
#[derive(Default)]
#[derive(Default)]
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! no variable that a value does not name, but for a path's ends and what a subtype prescribes, which come from types. So a part that lacks one of the
//! term's variables, in itself and, where it applies a path or `out_s`, in its types, holds no occurrence.
//! Which parts of a goal a search can pass by. A value that converts with the term has every variable of the term's normal form, and computing brings in
/// A variable's level and the fields projected from it, the innermost first. With no fields it is the whole variable.
/// constructor, record or path at an instance, and what takes that apart may then drop any variable.
/// How many variables of the root the value writes outside its blanks, up to `many`. No call is unfolded.
/// Of a stuck part of a pattern: it rests on a variable, or is a constant that is applied and no more. A constant's call may give a
/// Reads the term's η-long normal form from the left and collects its variables. It leaves out what conversion may ignore.
/// The mask's highest bit: a path is applied or `out_s` is used, so that types may bring variables.
/// The memory that an entry of a table is counted as.
/// The most variables that are sought. Each has a bit of a mask, from the lowest up.
/// The needs of the last search, kept for the next one with the same term, type, root, solved blanks and options.
/// The steps allowed for finding a term's variables after the first, or a pattern's one variable.
/// The variables that an occurrence has to name. With none, nothing is passed by.
/// What the parts of the goal name, read as they stand: nothing is computed but types.
/// Whether a part of a pattern, read at depth `d`, names a variable of the root outside its blanks.
const A_LOOK: u64 = 1_000;
const APPLIES: u64 = 1 << 63;
const BYTES: usize = 40;
const MOST: usize = 55;
fn stays_stuck(tc: &mut Tc, mut v: Val) -> bool {
fn writes(tc: &mut Tc, root: u32, a: Val, many: usize) -> usize {
fn writes_a_variable(tc: &mut Tc, root: Cx, v: Val, d: u32) -> bool {
impl Needs {
impl Needs {
impl Scan {
pub(crate) struct Last(Option<((Val, Val, Cx, u32, [bool; 2]), Rc<RefCell<Needs>>)>);
pub(crate) struct Needs {
struct Memos {
struct Scan {
type Path = (u32, Vec<Name>);
use antt_values::value::{ATOMS, OPEN};
use antt_values::{
use crate::no::Part;
use crate::Tc;
use crate::walk::Ty;
use std::cell::RefCell;
use std::collections::VecDeque;
use std::rc::Rc;
use super::Search;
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
