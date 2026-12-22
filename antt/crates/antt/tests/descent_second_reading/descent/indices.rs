





















































                                args.insert(slot, y);
                            let of_the_part = self.ty(&scope, b.ty);
                            None => {
                            return false;
                            scope.bind(b.name, Ix::Place(*part));
                            self.pattern(*part, of_the_part);
                            Some(x) => work.push((*x, y)),
                            }
                        ..
                        ..
                        args,
                        args: more,
                        before: 0,
                        con: Some(c),
                        con: Some(c),
                        con: Some(d),
                        fields,
                        fields,
                        fields: others,
                        for (part, b) in parts.iter().zip(&binders) {
                        grown = true;
                        indices: declared,
                        let (Some(p), Some(q)) = (a.field(slot), b.field(slot)) else {
                        match args.get(&slot) {
                        mut args,
                        named,
                        named,
                        None => return Ty::Unknown,
                        return Err(Unsatisfiable);
                        return self.unread();
                        return Ty::Unknown;
                        sizes[p.0 * n + q.0] != Arc::Nothing
                        sizes[x * n + y] = first.max(second);
                        Some(e) => (self.term(scope, *e, None), pat),
                        sort: same,
                        }
                        }
                        };
                    && !a.fields.path
                    && !b.fields.path
                    && a.fields.recursive.iter().all(|slot| {
                    && alike(a, b)
                    (self.headed[a], self.headed[b]) = (x, y);
                    .collect(),
                    .collect();
                    .map(|(slot, arg)| (slot.clone(), class(*arg)))
                    .map(|(slot, arg)| (slot.clone(), self.node(arg, hidden)))
                    _ => None,
                    _ => parts.iter().for_each(|p| self.pattern(*p, Ty::Unknown)),
                    _ => reading.ty(&scope, ty),
                    Arg::Named(n, e) if home.text.spelled(n.tok) == name => Some(*e),
                    ArgPat::Explicit(pat) => match given.next() {
                    ArgPat::Named(_, pat) => (self.unread(), pat),
                    args,
                    by_name.insert(slot, *e);
                    con: Some(*con),
                    continue;
                    continue;
                    fields: Rc::clone(fields),
                    for (slot, y) in more {
                    grown = true;
                    if !fields.named.contains(&slot) {
                    if c != d {
                    if second != Arc::Nothing && first.max(second) > sizes[x * n + y] {
                    let second = sizes[via * n + y];
                    let slot = Slot::Named(before, home.text.spelled(n.tok).to_string());
                    named: vec![*con],
                    None => Ty::Unknown,
                    Pat::Anon(_) => {}
                    Pat::Hyp(..) | Pat::Tuple(_) | Pat::Record(..) | Pat::Con { .. } => {
                    Pat::Var(x) => body.bind(Some(*x), value),
                    self.headed[a] = headed;
                    self.headed[a] = Some(Headed::Con {
                    self.headed[a] = Some(Headed::Tuple(xs));
                    self.headed[b] = headed;
                    self.out.equations.extend(declared.into_iter().zip(wanted));
                    self.passed_over = true;
                    self.same_as[a] = b;
                    self.same_as[b] = a;
                    self.same_as[b] = a;
                    self.same_as[b] = a;
                    Shape::Any => Ty::Unknown,
                    sizes[x * n + y] = Arc::AtMost;
                    Some(Headed::Con {
                    Some(Headed::Con {
                    Some(ty) => self.ty(&scope, ty),
                    Some(wanted),
                    Ty::Data {
                    Ty::Product(mut scope, binders) if binders.len() == parts.len() => {
                    work.extend(xs.iter().copied().zip(ys));
                    }
                    }
                    }
                    }
                    }
                    }
                    }),
                    }),
                    });
                    });
                    },
                    },
                (
                (
                (headed, None) => {
                (None, headed) => {
                (Some(Headed::Tuple(xs)), Some(Headed::Tuple(ys))) if xs.len() == ys.len() => {
                (Takes::ByName, Some(name)) => spine.args.iter().find_map(|a| match a {
                (Takes::Positional, _) => written.next().copied(),
                (x, y) => {
                ) if !fields.path && !others.path => {
                ) if same == decl.sort && declared.len() == wanted.len() => {
                ..
                .and_then(|ty| self.sort_at_the_head(&decl.home, ty));
                .and_then(|ty| self.sort_at_the_head(&sort_home, ty));
                .collect(),
                .map(|(slot, field)| (slot.clone(), field.0))
                .ty
                .ty
                // constructor or against a tuple of another length: nothing is made of it.
                // Which constructors they are is not read, one may compute, a tuple stands against a
                1 => return true,
                2 => return false,
                _ => None,
                _ => return self.unread(),
                _ => self.out.not_whole = true,
                _ => state[node] = 1,
                Arg::Explicit(_) => before += 1,
                Arg::Levels(_) => {}
                Arg::Named(n, e) => {
                args: (args.iter())
                beneath.push((at, of_the_field));
                con: *con,
                continue;
                env: BTreeMap::new(),
                explicit += 1;
                fields,
                fields: Rc::clone(fields),
                for y in 0..n {
                home: Rc::clone(&def.home),
                if at_most {
                if first == Arc::Nothing {
                indices,
                Ix::Place(at)
                let (Some(a), Some(b)) = (&forms[x], &forms[y]) else {
                let (value, pat) = match pat {
                let args = (args.iter())
                let at_most = sizes[x * n + y] == Arc::Nothing
                let first = sizes[x * n + via];
                let of_the_argument = match point[at].shape {
                let of_the_field = match field.ty.filter(|_| !plain) {
                let parts = parts.iter().map(|p| self.node(p, hidden)).collect();
                let plain = matches!(point[at].shape, Shape::Any);
                match pat {
                match ty {
                named,
                named: named.clone(),
                None => self.ty_within(&body, def.body, left),
                None => self.unread(),
                None => self.unread(),
                of_the_function: false,
                params,
                reading.pattern(at, of_the_argument);
                return self.variable(scope, *x);
                return;
                self.new_node(Some(Headed::Con {
                self.new_node(Some(Headed::Tuple(parts)))
                Slot::Explicit(k) => Some(explicit[*k]),
                Slot::Named(..) => by_name.get(&slot).copied(),
                Some(_) => Ty::Unknown,
                Some(e) => self.term(scope, e, want),
                Some(e) => self.term(scope, e, want),
                Some(g) if matches!(self.kind(g), GlobalKind::Con { .. }) => vec![g],
                Some(Slot::Explicit(explicit - 1))
                Some(Slot::Named(explicit, name.clone())).filter(|slot| apart.contains(slot))
                sort,
                written,
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }))
                }),
                };
                };
                };
                };
            (None, [one]) => Some(*one),
            (None, _) => None,
            (None, _) => reading.unread(),
            (Some(_), _) => named.iter().find(of).copied(),
            (Some(_), None) => reading.free(),
            (Some(ty), Some(at)) => {
            (Takes::ByName, None) | (Takes::Nothing, _) => None,
            (Takes::ByName, Some(name)) => {
            (Takes::Positional, _) => {
            (written.values()).for_each(|p| self.pattern(*p, Ty::Unknown));
            .collect()
            .collect(),
            .collect(),
            .collect(),
            .collect::<Vec<_>>()
            .fields
            .filter(|at| !self.met.contains(at))
            .filter_map(|slot| form.field(slot))
            .iter()
            .map(form)
            .map(|(k, above)| (Class(above.0), strength(k)))
            .map(|name| binder(&f.home, *name))
            .map(|p| matches!(p.parent, Some((_, true))))
            .recursive
            .values()
            // (an implicit field left out of a TERM is something that antt has filled in)
            // (of a dimension or a proof nothing is said)
            // (which constructor it is, or what a path constructor's indices say, is not read)
            _ => None,
            _ => None,
            Arg::Explicit(e) => Some(*e),
            Arg::Named(..) | Arg::Levels(_) => None,
            args,
            args,
            args.insert(slot, value);
            args: (written.iter())
            args: args.into_iter().map(|(s, n)| (s, Class(n))).collect(),
            before,
            break;
            con,
            con,
            con,
            con: chosen.get(&PlaceId(k)).copied(),
            counts[x.0] = true;
            env: BTreeMap::new(),
            false => self.unread(),
            fields,
            fields,
            fields,
            fields: Rc::clone(fields),
            fields: Some(fields),
            for pat in &def.pats {
            for x in 0..n {
            for y in 0..n {
            forms[k.0] = Some(Form {
            found
            head => match self.global(&home, head) {
            Head::Con(named) => named.clone(),
            Head::Global(g, _) => Some(*g),
            Head::Local(x) if spine.holes.is_empty() && spine.args.is_empty() => {
            Head::Sibling(tok) => home.text.declared.get(tok).copied(),
            home: Rc::clone(&sort.home),
            if a == b {
            if let Some(at) = at {
            indices,
            Ix::Con { con, fields, args } => {
            Ix::Hidden(k) => hidden + k,
            Ix::Place(place) => place.0,
            Ix::Tuple(parts) => {
            let (a, b) = (self.find(a), self.find(b));
            let at = slot.and_then(|slot| written.get(&slot)).copied();
            let explicit = spine.explicit().filter(|e| e.len() == fields.explicit)?;
            let explicit = spine.explicit()?;
            let fields = fields_of(prog, &[con]).filter(|f| !f.path)?;
            let found = s.beneath(node).into_iter().any(|n| visit(s, n, state));
            let given = match (place.takes, &place.spelled) {
            let mut body = Scope {
            let mut given = explicit.iter();
            let own = fields_of(prog, &[con]).filter(|f| !f.path)?;
            let parts = parts.iter().map(|p| self.term(scope, *p, None));
            let Some(slot) = slot else { continue };
            let value = at.map_or_else(|| self.free(), Ix::Place);
            let value = match written {
            let want = field
            let want = place
            let written = match &slot {
            match (self.headed[a].take(), self.headed[b].take()) {
            match (self.ty(&scope, decl.target), wanted) {
            match arg {
            match state[node] {
            named,
            named,
            named,
            named,
            named: named.clone(),
            node = self.same_as[node];
            None => (sort.params.iter().map(|_| self.unread()).collect(), None),
            None => Vec::new(),
            of_the_function: false,
            params: values,
            reading.pattern(at, Ty::Unknown);
            return Ix::Hidden(*known);
            return Ix::Tuple(parts.collect());
            return match given.next() {
            return self.unread();
            return self.unread();
            return self.unread();
            return Solved::Unsatisfiable;
            return Ty::Product(scope.clone(), binders.clone());
            return Ty::Unknown;
            return Ty::Unknown;
            return Ty::Unknown;
            return Ty::Unknown;
            return value.clone();
            return;
            scope.bind(field.name, value);
            scope.bind(param.name, value);
            self.env.insert(binder(&self.home, name), value);
            self.out.not_whole |= fields.as_ref().is_none_or(|f| f.indexed);
            self.outer.insert(x, k);
            self.pattern(*at, Ty::Unknown);
            self.pattern(at, of_the_field);
            Shape::Any => return,
            Shape::Con {
            Shape::Tuple(parts) => {
            sizes[x.0 * n + y] = Arc::Below;
            Some((above, true)) => Some(above),
            Some((con, prog.cons.get(&con)?, fields, explicit))
            Some((con, prog.cons.get(&con)?, own))
            Some((params, indices)) => (params, Some(indices)),
            Some((self.global(&home, spine.head)?, spine, explicit))
            Some(Headed::Con { args, .. }) => args.values().map(|n| self.find(*n)).collect(),
            Some(Headed::Tuple(parts)) => parts.iter().map(|n| self.find(*n)).collect(),
            sort,
            state[node] = 2;
            true => self.free(),
            Ty::Data {
            Ty::Product(..) | Ty::Unknown => (None, None),
            values.push(match given {
            written,
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            } => (named, fields, written),
            } => (Some(sort), Some((params, indices))),
            });
            });
            },
            };
            };
            };
            };
            };
        &self.above[class.0]
        &self.members[class.0]
        (0..self.same_as.len()).any(|n| self.find(n) == n && visit(self, n, &mut state))
        (chain.enumerate())
        (self.kind(g) == GlobalKind::Sort).then_some(g)
        (slot, place)
        (Some(c), Some(d)) => c == d,
        // (a field written by a name that another constructor of the same spelling has)
        // (a variable of the clause around a `where` block: that clause's matches may have determined it)
        // 0: not met, 1: on the way down, 2: done
        // A definition of one clause whose patterns are all variables, applied to exactly what the clause
        // takes, is its body. (An implicit argument of it is not looked for.)
        // the implicit fields that are written, each by the slot at which it is written
        /// How many explicit arguments stand before those: the parameters of a `mod _` block that
        /// the data type is declared in, seen from outside the block.
        _ => return None,
        _ => x.named == y.named,
        above: (0..n).map(above).collect(),
        above: point.place_ids().map(upward).collect(),
        args.push(a);
        args: BTreeMap<Slot, Ix>,
        args: BTreeMap<Slot, Node>,
        at = *f;
        before: usize,
        class: point.place_ids().map(|p| Class(p.0)).collect(),
        class: point.place_ids().map(|p| class(p.0)).collect(),
        class_of.insert(node, Class(class_of.len()));
        con: GlobalId,
        con: Option<GlobalId>,
        counts,
        counts: (point.places.iter())
        env: BTreeMap::new(),
        fields: Rc<Fields>,
        fields: Rc<Fields>,
        fn visit(s: &Solving, node: Node, state: &mut [u8]) -> bool {
        for (at, of_the_field) in beneath {
        for (param, value) in sort.params.iter().zip(params) {
        for (slot, field) in slotted(&decl.fields, &fields.named) {
        for (slot, field) in slotted(&decl.fields, &own.named) {
        for arg in &spine.args {
        for at in written
        for place in decl.params.iter().chain(&decl.indices) {
        for via in 0..n {
        for x in 0..n {
        for x in form
        forms,
        forms: (as_written(point, &BTreeMap::new()).into_iter())
        headed.filter_map(|(k, form)| Some((Class(k), form.as_ref()?)))
        headed: as_written(point, &equations.chosen),
        Headed::Con {
        Headed::Tuple(_) => None,
        home: Rc::clone(&f.home),
        if !grown {
        if !scope.of_the_function {
        if !sort.indices.is_empty() {
        if decl.indices.iter().filter(positional).count() != decl.indices.len() {
        if let (Some(def), Some(left)) = (prog.defs.get(&sort), unfoldings.checked_sub(1)) {
        if let Ix::Hidden(k) = value {
        if let Some(Headed::Con {
        if let Some(known) = self.outer.get(&x) {
        if let Some(name) = name {
        if let Some(value) = scope.env.get(&x) {
        if let Tm::Times(binders) = home.ast.get(t) {
        if let Tm::Tuple(parts) = home.ast.get(t) {
        if point[at].parent.is_none() && !reading.met.contains(&at) {
        if s.unify(a, b).is_err() {
        indices: Vec<Ix>,
        Ix::Con { args, .. } => args.values().any(|a| holds(a, among)),
        Ix::Con { con, fields, args }
        Ix::Hidden(k) => among.contains(k),
        Ix::Hidden(self.out.hidden - 1)
        Ix::Place(_) => false,
        Ix::Tuple(parts) => parts.iter().any(|p| holds(p, among)),
        let (a, b) = (s.node(a, places), s.node(b, places));
        let (mut by_name, mut before) = (BTreeMap::new(), spine.holes.len());
        let (named, fields, written) = match &point[place].shape {
        let (params, wanted) = match wanted {
        let (prog, home) = (self.prog, Rc::clone(&scope.home));
        let (prog, home) = (self.prog, Rc::clone(&scope.home));
        let (prog, point) = (self.prog, self.point);
        let (want, wanted) = match ty {
        let after = self.args.iter().filter_map(|a| match a {
        let at = slot.and_then(|slot| point.args.get(&slot)).copied();
        let chain = std::iter::successors(Some(place), |at| match point[*at].parent {
        let g = self.global(home, applied(home, t)?.head)?;
        let headed = self.forms.iter().enumerate();
        let holes = self.holes.iter().copied().collect::<Option<Vec<TmRef>>>()?;
        let indices = values.split_off(decl.params.len());
        let mut args = BTreeMap::new();
        let mut beneath = Vec::new();
        let mut grown = false;
        let mut scope = Scope {
        let mut state = vec![0; self.same_as.len()];
        let mut values = Vec::new();
        let mut work = vec![(a, b)];
        let mut written = explicit[before..].iter();
        let named = applied(&home, t).and_then(|spine| {
        let named = match spine.head {
        let of = |c: &&GlobalId| self.prog.cons.get(c).map(|k| k.sort) == want;
        let own = decl.params.iter().filter(positional).count();
        let positional = |p: &&Written| p.takes == Takes::Positional;
        let read = self.choose(&named, want).and_then(|con| {
        let read = self.choose(named, want).and_then(|con| {
        let row = (0..n).map(|y| (Class(y), sizes[x * n + y]));
        let slot = match (place.takes, &place.spelled) {
        let Some((con, decl, fields, explicit)) = read else {
        let Some((con, decl, own)) = read else {
        let Some((sort, spine, explicit)) = named else {
        let Some(before) = explicit.len().checked_sub(own + decl.indices.len()) else {
        let Some(decl) = prog.sorts.get(&sort) else {
        let Some(form) = form else { continue };
        let Some(spine) = applied(&home, t) else {
        let sort = &prog.sorts[&decl.sort];
        let sort_home = Rc::clone(&prog.sorts[&decl.sort].home);
        let strength = |k: usize| if k == 0 { Arc::AtMost } else { Arc::Below };
        let value = match (written.ty, at) {
        let value = match self.module_parameters.contains(&x) {
        match &self.headed[node] {
        match (want, named) {
        match head {
        match ix {
        members,
        members: point.place_ids().map(|p| vec![p]).collect(),
        members[class(place.0).0].push(place);
        met: BTreeSet::new(),
        module_parameters: (f.module_parameters.iter())
        named: Vec<GlobalId>,
        node
        of_the_function: true,
        Ok(())
        out: Equations::default(),
        outer: BTreeMap::new(),
        params: Vec<Ix>,
        passed_over: false,
        point,
        prog,
        return Equations::default();
        return Solved::TooMany;
        return Solved::Unsatisfiable;
        return Solved::Unsatisfiable;
        row.filter(|(_, arc)| *arc != Arc::Nothing).collect()
        same_as: (0..places + equations.hidden).collect(),
        scope.bind(written.name, value);
        self.args.get(slot).copied()
        self.class[place.0]
        self.counts[self.class(place).0]
        self.free()
        self.headed.push(headed);
        self.met.insert(place);
        self.named == named || self.con.is_some_and(|c| named.contains(&c))
        self.out.chosen.insert(place, con);
        self.out.hidden += 1;
        self.prog.table.get(g).kind
        self.same_as.len() - 1
        self.same_as.push(self.same_as.len());
        self.ty_within(scope, t, 8)
        self.unread.insert(self.out.hidden);
        Shape::Any | Shape::Con { fields: None, .. } => None,
        Shape::Any | Shape::Tuple(_) => false,
        Shape::Con {
        Shape::Con { fields, .. } => fields.as_ref().is_none_or(|f| f.indexed),
        Shape::Tuple(parts) => Some(Headed::Tuple(parts.iter().map(|p| p.0).collect())),
        sizes[x * n + x] = Arc::AtMost;
        Some(holes.into_iter().chain(after).collect())
        sort: GlobalId,
        Tm::Head(head) => (head, none),
        Tm::OpApp { op, args, .. } => (op, args.as_slice()),
        Ty::Data {
        unread, mut out, ..
        unread: BTreeSet::new(),
        value
        while let Some((a, b)) = work.pop() {
        while self.same_as[node] != node {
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
        } => Some(Form {
        } => Some(Headed::Con {
        }) = &s.headed[*node]
        }),
        }),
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
    // (only a constructor of an indexed data type has any)
    // (something smaller than itself: no value satisfies the equations, though no cycle showed it)
    // a class for each node that stands for itself
    // every field that counts is at most the other; and what is at most, or below, something that is at
    // field that counts is below its constructor's class; one constructor with at most the other's at
    // How the sizes stand, a row per class: the least relation such that a class is at most itself; a
    // most, or below, a third is so of the third.
    // the patterns beyond the written signature, and those that stand at no argument that is told apart
    /// a `×` type; each component's type is read when a tuple pattern takes it apart
    /// a constructor that is no path constructor, on all its explicit fields
    /// a data type applied: a value for each of its own parameters and for each index
    /// A value of which the text says nothing and antt knows nothing either: it is what the
    /// A value that the patterns do not show, by its number: an argument or a field for which no pattern
    /// A value that the text gives and this reading does not read.
    /// an equation was passed over
    /// each use from outside gives anew.
    /// equations make it.
    /// for one value. In a data declaration such a variable is a parameter of a `mod _` block, which
    /// how many hidden values they speak of
    /// in truth be another of that name. [`fields_of`] reads such a name only if the same fields count in all
    /// is written, a variable bound outside the function, a term that is not read.
    /// It is the signature of the function being read, where a variable that is bound outside stands
    /// Make `a` and `b` one, and with them whatever that forces to be one: the fields of one constructor
    /// no value satisfies them
    /// per class: it is a field that counts of some class's constructor
    /// per class: its places (none, if the patterns do not show the value)
    /// per class: the classes whose value bounds its value's size, itself among them
    /// per node that stands for itself: what its value is headed by, if that is known
    /// per node: the node that it has been found equal to, or itself
    /// read, the only one there is.
    /// Some equation of the point is not read, or not whole: antt, which evaluates, may know of more
    /// stands for one only.
    /// that is no path constructor, the components of tuples.
    /// that it stands for, so the two sizes compare alike whichever is meant.
    /// that the match makes equal.
    /// the class of each place
    /// The classes whose values are headed by a constructor.
    /// the constructors that the written name may stand for, sorted
    /// The data type at the head of the written type `t`.
    /// The equations of the pattern at `place`, whose declared type is `ty`, and of the patterns beneath it.
    /// The explicit arguments in order; `None` for a section.
    /// The global that `head` names, if it names one.
    /// the hidden values of which antt may know more than that they are some value
    /// The node of `ix`; the places come first and the hidden values after them, from `hidden` on.
    /// The nodes directly beneath `node`, which stands for itself.
    /// the parameters of the `mod _` blocks that the function stands in
    /// the patterns as refined; `true` if an equation was passed over
    /// the places whose pattern has been met
    /// the value at a place of the point
    /// the variables bound outside the function that its signature mentions
    /// The written term `t`, which stands at a type whose data type is `want`, if that is read.
    /// The written type `t`.
    /// they leave more than [`MANY`] classes
    /// Whether a term headed by a name that may stand for `named` is taken for the same constructor. It may
    /// Whether some value would have to hold itself.
    /// Which constructor the pattern at a place means, where its declared type says so or the name
    /// Which of the constructors `named` is meant at a type whose data type is `want`; where that is not
    /// which of them it is, where that is read
    /// … through at most `unfoldings` definitions, one inside another.
    above: Vec<Vec<(Class, Arc)>>,
    apart: &BTreeSet<Slot>,
    args.reverse();
    args: BTreeMap<Slot, Class>,
    args: Vec<&'a Arg>,
    class: Vec<Class>,
    Con {
    Con {
    con: Option<GlobalId>,
    counts: Vec<bool>,
    Data {
    env: BTreeMap<BinderId, Ix>,
    fields: Rc<Fields>,
    fn beneath(&self, node: Node) -> Vec<Node> {
    fn bind(&mut self, name: Option<antt_elab::token::TokIx>, value: Ix) {
    fn choose(&self, named: &[GlobalId], want: Option<GlobalId>) -> Option<GlobalId> {
    fn explicit(&self) -> Option<Vec<TmRef>> {
    fn find(&self, mut node: Node) -> Node {
    fn free(&mut self) -> Ix {
    fn global(&self, home: &Home, head: &Head) -> Option<GlobalId> {
    fn has_a_cycle(&self) -> bool {
    fn kind(&self, g: GlobalId) -> GlobalKind {
    fn new_node(&mut self, headed: Option<Headed>) -> Node {
    fn node(&mut self, ix: &Ix, hidden: usize) -> Node {
    fn pattern(&mut self, place: PlaceId, ty: Ty) {
    fn sort_at_the_head(&self, home: &Home, t: TmRef) -> Option<GlobalId> {
    fn term(&mut self, scope: &Scope, t: TmRef, want: Option<GlobalId>) -> Ix {
    fn ty(&mut self, scope: &Scope, t: TmRef) -> Ty {
    fn ty_within(&mut self, scope: &Scope, t: TmRef, unfoldings: u8) -> Ty {
    fn unify(&mut self, a: Node, b: Node) -> Result<(), Unsatisfiable> {
    fn unread(&mut self) -> Ix {
    fn variable(&mut self, scope: &Scope, x: BinderId) -> Ix {
    for (a, b) in &equations.equations {
    for (node, k) in &class_of {
    for (slot, written) in slotted(&signature, apart) {
    for (y, form) in forms.iter().enumerate() {
    for at in point.place_ids() {
    for node in (0..s.same_as.len()).filter(|n| s.find(*n) == *n) {
    for place in point.place_ids() {
    for x in 0..n {
    forms: Vec<Option<Form>>,
    head: &'a Head,
    headed: Vec<Option<Headed>>,
    Hidden(usize),
    holes: &'a [Option<TmRef>],
    home: Rc<Home>,
    if !point.places.iter().any(|p| may_have(&p.shape)) {
    if (0..n).any(|x| sizes[x * n + x] == Arc::Below) {
    if n > MANY {
    if s.has_a_cycle() {
    let (head, holes) = match home.ast.get(at) {
    let (mut at, mut args) = (t, Vec::new());
    let above = |x: usize| {
    let alike = |x: &Form, y: &Form| match (x.con, y.con) {
    let class = |node: Node| class_of[&s.find(node)];
    let form = |headed: Option<Headed>| match headed? {
    let headed = |(k, place): (usize, &super::Place)| match &place.shape {
    let may_have = |shape: &Shape| match shape {
    let mut class_of: BTreeMap<Node, Class> = BTreeMap::new();
    let mut counts = vec![false; n];
    let mut explicit = 0;
    let mut forms: Vec<Option<Form>> = vec![None; n];
    let mut members = vec![Vec::new(); n];
    let mut reading = Reading {
    let mut s = Solving {
    let mut scope = Scope {
    let mut sizes = vec![Arc::Nothing; n * n];
    let n = class_of.len();
    let none: &[Option<TmRef>] = &[];
    let places = point.places.len();
    let Reading {
    let refined = Refined {
    let signature = telescope(&f.home, f.ty).0;
    let slot = |place: &'p Written| {
    let upward = |place: PlaceId| {
    let whole = |(a, b): &(Ix, Ix)| !holds(a, &unread) && !holds(b, &unread);
    loop {
    match ix {
    members: Vec<Vec<PlaceId>>,
    met: BTreeSet<PlaceId>,
    module_parameters: BTreeSet<BinderId>,
    named: Vec<GlobalId>,
    of_the_function: bool,
    out
    out.not_whole |= !out.equations.iter().all(whole);
    out: Equations,
    outer: BTreeMap<BinderId, usize>,
    passed_over: bool,
    Place(PlaceId),
    places.iter().map(slot).collect()
    places: &'p [Written],
    point.places.iter().enumerate().map(headed).collect()
    point: &'a Point,
    Product(Scope, Vec<Binder>),
    prog: &'a Program,
    pub chosen: BTreeMap<PlaceId, GlobalId>,
    pub equations: Vec<(Ix, Ix)>,
    pub fn above(&self, class: Class) -> &[(Class, Arc)] {
    pub fn class(&self, place: PlaceId) -> Class {
    pub fn counts(&self, place: PlaceId) -> bool {
    pub fn field(&self, slot: &Slot) -> Option<Class> {
    pub fn forms(&self) -> impl Iterator<Item = (Class, &Form)> {
    pub fn is(&self, named: &[GlobalId]) -> bool {
    pub fn members(&self, class: Class) -> &[PlaceId] {
    pub hidden: usize,
    pub not_whole: bool,
    Refined {
    Refined(Refined, bool),
    s.headed.extend((0..equations.hidden).map(|_| None));
    same_as: Vec<Node>,
    Solved::Refined(refined, s.passed_over)
    Some(Applied { head, holes, args })
    TooMany,
    Tuple(Vec<Ix>),
    Tuple(Vec<Node>),
    Unknown,
    unread: BTreeSet<usize>,
    Unsatisfiable,
    while let Tm::App(f, a) = home.ast.get(at) {
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    } = reading;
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
#[derive(Clone)]
#[derive(Clone)]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
#[derive(Clone, Debug)]
#[derive(Clone, Default)]
#[derive(Clone, Default)]
) -> Vec<(Option<Slot>, &'p Written)> {
// ------------------------------------------------------------------------------ the equations
// ------------------------------------------------------------------------------ what follows from them
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! it is visibly a variable, a constructor that is no path constructor on all its explicit fields, or a
//! main.rs states the equations, what is derived from them and why that is sound.
//! Nothing here is evaluated, but in a type: a definition of one clause whose patterns are all variables is
//! replaced by its body (up to eight, one inside another), as `coverage_second_reading` does. A written term is read as far as
//! them ([`read`]), and what follows from them for the sizes at its places ([`solve`]). The header of
//! tuple. Anything else is a value of which nothing is known, each occurrence its own.
//! What a match on an indexed data type makes equal: the index equations of a point, as the text gives
/// `apart` of its signature ([`super::told_apart`]).
/// A point's patterns as its index equations refine them.
/// A side of an index equation, or a part of one.
/// A value while the equations are being solved: an index into [`Solving::nodes`].
/// A written type, as far as it is read.
/// counts toward.
/// for a proof, and for an implicit place that has no name or is not among `apart` ([`super::told_apart`]).
/// No value satisfies the equations.
/// out for: a pass takes the cube of their number, and passes are made until nothing grows.
/// that is read.
/// The constructor that the values of a class are headed by, with the class of each field that is known.
/// The head of an application and what it is applied to: an operator's holes, then the arguments.
/// The index equations of `point`, a point of `f`, whose written patterns are sure to stand at the places
/// The index equations of one point.
/// The most classes (those of hidden values and of the forms in the sides among them) that the sizes are worked
/// The patterns of `point` as they are written: every place a class of its own, below the places that it
/// The patterns of `point` refined by `equations`.
/// The places of a written telescope, each with the slot that a pattern written for it stands at; `None`
/// The reading of one point's equations.
/// Values of a point that are one value: an index into the lists of [`Refined`].
/// What came of solving a point's equations.
/// What the patterns at the places of `point` are headed by, `chosen` saying which constructor is meant where
/// What the variables of one declaration's written types stand for.
/// Whether `ix` holds one of the hidden values `among`.
const MANY: usize = 128;
enum Headed {
enum Ty {
fn applied(home: &Home, t: TmRef) -> Option<Applied<'_>> {
fn as_written(point: &Point, chosen: &BTreeMap<PlaceId, GlobalId>) -> Vec<Option<Headed>> {
fn holds(ix: &Ix, among: &BTreeSet<usize>) -> bool {
impl Applied<'_> {
impl Form {
impl Reading<'_> {
impl Refined {
impl Scope {
impl Solving {
pub enum Ix {
pub enum Solved {
pub fn as_they_are(point: &Point) -> Refined {
pub fn read(prog: &Program, f: &Function, apart: &BTreeSet<Slot>, point: &Point) -> Equations {
pub fn solve(point: &Point, equations: &Equations) -> Solved {
pub struct Class(usize);
pub struct Equations {
pub struct Form {
pub struct Refined {
pub(super) fn slotted<'p>(
struct Applied<'a> {
struct Reading<'a> {
struct Scope {
struct Solving {
struct Unsatisfiable;
type Node = usize;
use antt_elab::ast::{Arg, ArgPat, Binder, BinderId, GlobalId, Head, Pat, Tm, TmRef};
use antt_elab::scope::GlobalKind;
use crate::decide::{Home, Place as Written, Program, Takes, telescope};
use crate::read::Function;
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;
use super::{Arc, Fields, PlaceId, Point, Shape, Slot, binder, fields_of};
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
