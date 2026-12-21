



















































                        .and(cc.computes_the_type(b, early))
                        .map(|()| false),
                        // (the equations may make them one once they are computed as other terms are)
                        continue;
                        it
                        open.push((new, 0));
                        self.met_again(a, true, Met::Written);
                        self.met_again(b, true, Met::Written);
                        self.s.graph.at_two_types.push(pair);
                        self.s.graph.glanced_at.insert([a, b]);
                        self.s.graph.long_types.push(pair);
                        star
                    && args.len() == shared as usize =>
                    .chain(data.cons.iter().map(|it| !it.fields.is_empty()));
                    .chain(data.sorts.iter().map(|_| true))
                    .field_by_name(ty, record, label)
                    .m
                    .unwrap_or(Val::DEAD)
                    0 => *parts.next().expect("a part"),
                    _ => it,
                    Err(new) => {
                    false => (cc.computes_the_type(a, early))
                    first.or(self.s.graph.at_types.get(&(t, of?)).copied())
                    if binds && terms.lams(it).0 > 0 {
                    it.normal.get_or_insert(n);
                    let first = (self.type_of(first) == Some(of?)).then_some(first);
                    let n = self.take(t, Place::At(Val::NONE), Met::InAType);
                    None => {
                    of = self.type_in_sight(ty);
                    Ok(known) => known,
                    return Val::DEAD;
                    self.computes(ty, n);
                    self.s.graph[ty].normal = Some(n);
                    self.tc.m.pi_dom(pi)
                    self.told(n)
                    self.type_at(it.place)
                    Some(false) => {
                    Some(true) => {}
                    true => Some(true),
                    Val::DEAD
                    }
                    }
                    }
                    }
                    } else {
                && !(early && self.s.graph.glanced_at.contains(&[a, b]))
                && !self.s.classes.same(a, b)
                (!early).then_some(())?;
                (false, _, Place::ArgumentOf(it) | Place::PartOf(it, _)) => Some(it),
                (self.of_a_reference(t).or_else(|| self.tc.infer(cx, t).ok())).unwrap_or(Val::DEAD)
                (self.ty(first) == ty).then_some(first).or_else(|| {
                (Shape::Cases(m.out().app(f, &args)), parts)
                (true, Shape::App | Shape::Proj(_), _) => Some(self.s.graph.parts(n)[0]),
                _ => None,
                _ => unreachable!("by parts"),
                _ if unread || !by_parts => m.eval_in(self.cx.env, graph[n].term),
                all[all.len() - 1],
                continue;
                continue;
                FIELDS
                graph.order.push(n);
                if let Node::Elim(d, .., shared, _) = m.node(f)
                if met == Met::Normal {
                if pi.tag() != Tag::Pi {
                if pi.tag() == Tag::Pi {
                if self.tc.m.labels(ty) == labels =>
                it.waits() || m.is_operation(it)
                let (cases, mut parts) = (self.tc.m.shift(cases, depth), parts.iter());
                let (d, _, con, _) = self.tc.m.con_of(c);
                let (part, place) = self.part(n, k);
                let (terms, all) = (self.tc.m.terms, self.tc.m.terms.children(cases));
                let (terms, data) = (m.terms, m.data(d));
                let (ty, record) = (self.forced(ty), self.val(parts[0]));
                let args = Vec::from_iter(all[1..].iter().map(put));
                let args = Vec::from_iter(args.iter().zip(binds).map(kept));
                let binds = (data.params.iter().map(|_| false))
                let it = m.eval_in(self.cx.env, graph[n].term);
                let kept = |(&it, binds)| {
                let parts = args.iter().filter(|&&it| it == star).count();
                let parts = graph.parts(n).iter().rev().filter(|&&it| it != Id::NONE);
                let pi = self.forced(pi);
                let pi = self.forced(pi);
                let pi = self.ty(f);
                let pi = self.ty(parts[0]);
                let put = |&it: &Tm| match terms.lams(it).0 {
                let read = |cc: &mut Self| match cc.one_type([a, b], early)? {
                let star = m.out().mk(Node::Star);
                let ty = if it.tells {
                let ty = self.tc.m.reference(Node::Data(d, con.sort, Levels::NONE));
                let ty = self.ty(parts[0]);
                let x = self.val(parts[1]);
                match read(self) {
                match self.begin(part, place, met) {
                n
                None => self.stays_unread(ty),
                None if early => return None,
                open.pop();
                Place::ArgumentOf(self.s.graph.parts(n)[0]),
                return done;
                self.end(n);
                self.s.graph[n].ty = ty.some().unwrap_or(Val::DEAD);
                self.tc
                self.tc.app(all[0], &args)
                self.tc.m.eval_in(cx.env, ty)
                self.tc.m.pi_cod(pi, x)
                Shape::App => m.app(parts()[0], parts()[1]),
                Shape::Con(c) => m.con_value(c, &parts()),
                Shape::Proj(label) => m.proj(parts()[0], label),
                Shape::Rec(labels) => m.record_value(labels, &parts()),
                Some(m.terms.mask(graph[n].term))
                Some(t) => {
                todo.extend(graph.parts(n).iter().filter(waits));
                todo.extend(parts.map(|&it| (it, false)));
                todo.extend(std::mem::take(&mut it.aside).then_some((n, true)));
                todo.pop();
                todo.push(on);
                ty = self.type_at(place);
                unread.into_iter().for_each(|it| self.stays_unread(it));
                }
                }
                }
                }
                }
                }
                } else {
                } else {
                })
                };
                };
                };
                };
            && data.params.is_empty()
            && data.sorts[con.sort as usize].indices.is_empty()
            &mut *self.tc.m,
            (_, Node::Def(..)) if itself => Root::Call,
            (_, true) => Bound::ALaterType.most(),
            (Shape::App | Shape::Proj(_), _) => graph[graph.parts(n)[0]].root,
            (Shape::Cases(_), _) | (_, Node::Elim(..)) => Root::Match,
            (Shape::Con(c), View::Data(..)) if self.tc.builds(c, ty) => self.tc.m.con_ref(c).at,
            (Shape::Rec(labels), View::Record(..) | View::RecTy(..))
            (Shape::Whole, _) => !m.terms.children(graph[n].term).is_empty(),
            (Shape::Whole, Node::Def(..)) => {
            (Shape::Whole, Node::Elim(..)) | (Shape::Cases(_), _) => true,
            (terms.children(cases)[1..].iter().zip(0..)).filter(|it| terms.lams(*it.0).0 == 0);
            (true, _) => AT_A_GLANCE,
            ),
            *k += 1;
            ..graph[form].clone()
            .entry_type(ty, which, k, |m, j| m.later_in(env, fields[j]))
            .is_some_and(|(a, b)| a == b || self.one_type([a, b], false) == Some(true))
            .m
            _ => (all[k], within),
            _ => (Shape::Whole, 0),
            _ => bound.most(),
            _ => false,
            _ => None,
            _ => return Val::DEAD,
            _ => Root::Rigid,
            _ => self.tc.m.infers(t),
            _ => Val::NONE,
            _ => {
            _ if let Some(x) = self.tc.m.terms.var(t) => self.tc.m.type_at(cx, cx.depth - 1 - x),
            a == b
            all.append(&mut self.s.graph.long_types);
            aside: met == Met::InAType,
            Err(new) => vec![(new, 0)],
            found => found,
            hides: None,
            if graph[n].val != Val::NONE {
            if graph[n].val == Val::NONE && by_parts && !unread {
            if it.ty != Val::NONE {
            if let [Some(a), Some(b)] = pair.map(|it| self.type_of(it))
            if parts_done {
            if seen.is_none() {
            if todo.len() > before {
            let &(n, k) = open.last().expect("a term");
            let ([a, b], depth) = (both.map(|it| self.val(it)), self.cx.depth as usize);
            let (steps, v) = (self.for_a_type(early).1, self.val(ty));
            let [a, b] = both.map(|it| self.s.graph[it].normal.unwrap_or(it));
            let at = self.s.graph[*above].parts[0] as usize + *k;
            let before = todo.len();
            let by_parts = !matches!(graph[n].shape, Shape::Whole | Shape::Cases(_));
            let done = if k < self.s.graph.parts(n).len() {
            let graph = &self.s.graph;
            let it = &mut graph[n];
            let it = &self.s.graph[n];
            let m = &mut *self.tc.m;
            let on = match (it.tells, it.shape, it.place) {
            let parts = || Vec::from_iter(graph.parts(n).iter().map(|&it| graph[it].val));
            let seen = self.tc.a_look(steps, |tc| tc.m.conv_ty(depth, a, b));
            let Some((above, k)) = open.last_mut() else {
            let steps = self.for_a_type(early).1;
            let t = self.tc.m.quote_at(self.cx, v, ty);
            let ty = self.ty(it);
            let ty = self.ty(n);
            let unread = graph.parts(n).contains(&Id::NONE);
            let v = match graph[n].shape {
            let waits = |it: &&Id| graph[**it].val == Val::NONE;
            let waits = |on: &Id| *on != Id::NONE && self.s.graph[*on].ty == Val::NONE;
            match (self.tc).normal_within(steps, self.cx, (v, Val::NONE), true) {
            may_compute: false,
            may_compute: false,
            Node::App(..) => (Shape::App, 2),
            Node::App(f, args)
            Node::Con(c, _) => self.has_one_type(c),
            Node::Con(c, fields) => (Shape::Con(c), fields.len()),
            Node::Nat(_) | Node::Big(_) | Node::Char(_) | Node::Str(_) => m.eval_in(self.cx.env, t),
            Node::Proj(_, label) => (Shape::Proj(label), 1),
            Node::Rec(labels, fields) => (Shape::Rec(labels), fields.len()),
            normal: (met == Met::Normal).then_some(n),
            normal: Some(n),
            of,
            of: None,
            Ok(known) => return known,
            parts: [from as u32, (from + parts) as u32],
            parts: [from, from + parts.len() as u32],
            place,
            Place::ArgumentOf(f) => {
            Place::At(ty) => ty,
            Place::Head => Val::DEAD,
            Place::PartOf(n, k) => self.type_of_part(n, k as usize),
            return Err(n);
            return Ok(n);
            return self.along_the_cases(t, Some(self.among_cases(cases, k)));
            return Some(known);
            return Some(known);
            root: Root::Rigid,
            root: Root::Rigid,
            seen == Some(true)
            self.computes(both[0], both[1]);
            self.met_again(n, whole, met);
            self.of_a_reference(all[0]).expect("an eliminator"),
            self.s.classes.typed(&self.s.graph, n);
            self.s.forms.stands_whole(n);
            self.s.graph.order.push(n);
            self.s.graph.parts[at] = done;
            self.s.graph[n].of = Some(self.type_in_sight(ty)?);
            self.s.graph[n].val = v;
            self.tc.m.force(ty)
            self.tc.unnamed(t)
            self.type_in_sight(ty)
            shape,
            shape,
            Shape::App => (
            Shape::App => [0, 0],
            Shape::App => self.tc.app(parts[0], &parts[1..]),
            Shape::App if !parts.contains(&Id::NONE) => {
            Shape::App if k == 0 => (self.tc.app(all[0], &all[1..all.len() - 1]), Place::Head),
            Shape::Cases(_) => self.along_the_cases(t, None),
            Shape::Cases(cases) => (all[1 + self.among_cases(cases, k)], within),
            Shape::Cases(cases) => {
            Shape::Cases(it) => [4, it.0],
            Shape::Cases(it) => Some(m.terms.mask(it)),
            Shape::Con(c) => [2, c.0],
            Shape::Con(c) => self.tc.mk(Node::Con(c, parts)),
            Shape::Con(c) => {
            Shape::Proj(_) => (all[0], Place::Head),
            Shape::Proj(label) => [1, label.0],
            Shape::Proj(label) => self.tc.mk(Node::Proj(parts[0], label)),
            Shape::Proj(label) if !parts.contains(&Id::NONE) => {
            Shape::Rec(labels) => [3, labels.0],
            Shape::Rec(labels) => self.tc.mk(Node::Rec(labels, parts)),
            Shape::Whole => [5, term.0],
            Shape::Whole => unreachable!("no parts"),
            Shape::Whole if !m.terms.children(graph[n].term).is_empty() => {
            Some(first) if !tells => {
            tells,
            tells: true,
            term: t,
            todo.pop();
            ty
            ty,
            unreachable!("a record value")
            val,
            whole,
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
            } else if let Some(on) = on.filter(waits) {
            } else if met == Met::Normal && it.normal.is_none() || met != Met::InAType && it.aside {
            } else {
            } else {
            };
            };
            };
            };
        !all.is_empty()
        &mut self.terms[n.ix()]
        &self.parts[from as usize..to as usize]
        &self.terms[n.ix()]
        (0..self.terms.len() as u32).map(Id)
        (bound, steps)
        (it.may_compute, it.hides, it.root) = (may, hides, root);
        (ty != Val::DEAD).then_some(())?;
        );
        a.zip(b)
        data.levels == 0
        for &pair in &all {
        graph.at_types.extend(of.map(|of| ((t, of), n)));
        graph.parts.extend(parts);
        graph.parts.resize(from + parts, Id::NONE);
        graph.spelled.entry(t).or_insert(n);
        graph.terms.push(Term {
        graph.terms.push(Term {
        graph[ty].may_compute && graph[ty].normal.is_none() && !graph.too_long.contains(&ty)
        if !early {
        if !self.s.graph[n].aside {
        if let Shape::Cases(cases) = self.s.graph[n].shape {
        if let Some(&known) = self.s.graph.compared.get(&both) {
        if let Some(&known) = self.s.graph.types.get(&ty) {
        if let Some(n) = found {
        if one {
        if parts > 0 {
        if self.is_unread(ty) {
        if self.s.graph[n].of.is_none() {
        if ty == Val::DEAD {
        if whole && !std::mem::replace(&mut graph[n].whole, true) && !graph[n].aside {
        let ((shape, parts), m) = (self.shape_of(t), &mut *self.tc.m);
        let (_, data, con, _) = self.tc.m.con_of(c);
        let (env, fields) = (self.cx.env, self.tc.m.terms.children(t));
        let (graph, m) = (&self.s.graph, &mut *self.tc.m);
        let (n, from) = (Id(graph.len() as u32), graph.parts.len() as u32);
        let (n, from) = (Id(graph.len() as u32), graph.parts.len());
        let (t, cx) = (self.s.graph[n].term, self.cx);
        let (t, within) = (self.s.graph[n].term, Place::PartOf(n, k as u32));
        let (ty, levels) = (m.type_of_reference(t)?, m.terms.levels_at(t)?);
        let (ty, m) = (
        let (whole, mut ty, mut of) = (!matches!(place, Place::Head), Val::NONE, None);
        let [a, b] = [a, b].map(|it| {
        let [from, to] = self[n].parts;
        let all = self.tc.m.terms.children(t);
        let all = self.tc.m.terms.children(t);
        let args = &all[1..1 + upto.unwrap_or(all.len() - 1)];
        let args = m.run_of(&args);
        let args = Vec::from_iter(args.iter().map(|&it| m.later_in(self.cx.env, it)));
        let bound = self.shares.for_a_type();
        let early = !self.shares.reads_long_types;
        let found = match self.s.graph.spelled.get(&t).copied() {
        let graph = &mut self.s.graph;
        let graph = &mut self.s.graph;
        let graph = &mut self.s.graph;
        let graph = &self.s.graph;
        let hidden = graph.parts(n).iter().filter_map(|&it| graph[it].hides);
        let hides = hidden.chain(own).reduce(|a, b| a | b);
        let it = &mut self.s.graph[n];
        let itself = match (graph[n].shape, m.node(graph[n].term)) {
        let label = self.tc.m.terms.labels(labels)[k];
        let m = &mut *self.tc.m;
        let m = &mut *self.tc.m;
        let may = itself || graph.parts(n).iter().any(|&it| graph[it].may_compute);
        let mut all = std::mem::take(&mut self.s.classes.untyped);
        let mut open = match self.begin(t, place, met) {
        let mut todo = vec![(n, false)];
        let mut todo = vec![n];
        let mut todo = vec![n];
        let n = self.take(t, Place::At(Val::NONE), Met::InAType);
        let named = named.unwrap_or_else(|| self.tc.m.quote_at(self.cx, v, ty));
        let named = self.tc.evaluated(self.cx, v, ty);
        let one = if unread.is_empty() {
        let own = match graph[n].shape {
        let parts = self.s.graph.parts(n).to_vec();
        let root = match (graph[n].shape, m.node(graph[n].term)) {
        let Shape::Rec(labels) = self.s.graph[record].shape else {
        let stars =
        let steps = match (early, self.for_search) {
        let t = self.s.graph[n].term;
        let t = self.tc.unnamed(named);
        let t = self.written(ty, Val::NONE);
        let tells = match self.tc.m.node(t) {
        let terms = self.tc.m.terms;
        let ty = match place {
        let ty = self.forced(ty);
        let ty = self.ty(n);
        let unread = Vec::from_iter(both.into_iter().filter(|&it| self.is_unread(it)));
        let val = match m.node(t) {
        let which = match (self.s.graph[n].shape, self.tc.m.view(ty)) {
        loop {
        m.along(ty, args, upto.is_some())
        match m.node(t) {
        match self {
        match self.s.graph[n].shape {
        match self.s.graph[n].shape {
        match shape {
        matches!(self[n].shape, Shape::Con(_) | Shape::Rec(_)) || self.is_literal(n)
        Ok(n)
        self.0 as usize
        self.comes_to(self.s.graph.parts(record)[k], Shape::Proj(label), &[record]);
        self.computes(n, form);
        self.end(n);
        self.named.extend((t != named).then_some([t, named]));
        self.notes_its_short_form(n);
        self.s.classes.add(graph, n);
        self.s.classes.add(graph, n);
        self.s.classes.sign(&self.s.graph, n);
        self.s.classes.sign(graph, n);
        self.s.graph.compared.insert(both, one);
        self.s.graph.too_long.insert(ty);
        self.s.graph.types.insert(ty, n);
        self.s.graph[n].of
        self.s.graph[n].ty
        self.s.graph[n].val
        self.shares.a_type_in_vain(self.shares.for_a_type());
        self.spelled.contains_key(&t)
        self.take(t, Place::At(ty), Met::Written)
        self.tc
        self.tc.m.meter.probe();
        self.tc.m.meter.probe();
        self.tc.normal(self.cx, v, ty, false).unwrap_or_else(|| {
        self.tc.spend(1);
        self.terms.len()
        self.ty(form);
        self.val(form);
        self[n].shape == Shape::Whole && antt_values::Machine::is_literal(self[n].val)
        Some(())
        Some(m.closed(Lenv::new(levels, self.cx.held()), ty))
        Some(n)
        Some(one)
        stars.map(|it| it.1).nth(k).expect("a part")
        ty.some().unwrap_or(Val::DEAD)
        while let Some(&n) = todo.last() {
        while let Some(&n) = todo.last() {
        while let Some((n, parts_done)) = todo.pop() {
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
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
    /// `NONE`: not asked yet; `DEAD`: not to be had
    /// `Ok`: it is in sight. `Err`: it is new, and its parts are to be read.
    /// A constructor's application, a literal or a record value.
    /// a definition may unfold in it
    /// a definition that unfolds, or a native operation
    /// a function and one argument
    /// A term that takes a λ or a record value apart, and computes to `form`. It is written as that, since the kernel infers no type at such a head.
    /// A type as it is written, taken into sight.
    /// An eliminator at its parameters, motives and methods. The λs that bind what it hands over belong to the shape, which has stars for the others.
    /// applied or projected
    /// as it is written, or as far as it has been computed
    /// equations to join. What takes long waits until the cheap means are over. Whether there was any to read.
    /// in a type
    /// in the place of a part that is still being read
    /// It counts as it is written.
    /// it is a normal form, and so are its parts
    /// it stands as a side, an argument or a field
    /// it was met in a type alone, and is not computed
    /// its normal form, once that was read
    /// its type follows from the term
    /// Its type; `DEAD` if there is none to be had.
    /// Its value, with calls folded.
    /// no parts
    /// Of an eliminator at its cases, the place of part `k` among the arguments.
    /// of pairs of them, whether they convert
    /// pairs of terms that are built alike, at types that were not seen to be one
    /// pairs of terms whose types took long to read, and these types
    /// Reads the types of the terms that would be one if these were. Of two that do not convert, what they compute to comes into sight, for the
    /// Takes a term into sight, with its parts. It has to be well typed, and to have no names of binders.
    /// Takes what a type computes to into sight. None: `early`, and it is long.
    /// the argument of this function
    /// The bound on the next type, and its steps.
    /// the first term of each spelling, and the others by their types
    /// the part of this number
    /// The projection of a record value, taken into sight so that it joins others of its class. It is written as the field.
    /// The same, taken into sight.
    /// The term over other parts, all under `depth` more variables.
    /// the terms that may be computed, each after its parts
    /// The type in head form, if it has this tag.
    /// The type of a term that does not tell it, as a term in sight.
    /// The type of a term that tells it.
    /// The type of an eliminator at its cases, or of the argument of this number.
    /// the type of one that does not tell it, as a term in sight, once it was wanted
    /// The type that a constructor's application, a record value or an eliminator asks of its part.
    /// the types that were read, by their values
    /// The value, of this type, as it is written, with its calls folded.
    /// The variables, as a term's mask has them, that it names where congruence does not reach; `None` if it has no such place.
    /// those whose normal forms are too long to read
    /// Two words that terms share if they have one shape.
    /// Whether a term of this spelling is in sight.
    /// Whether the constructor builds one type alone.
    /// Whether the two stand at one type, whatever the equations say.
    /// Whether two types in sight are seen to convert. None: `early`, and it takes long to see.
    App,
    ArgumentOf(Id),
    aside: bool,
    At(Val),
    at_types: Map<(Tm, Id), Id>,
    Call,
    Cases(Tm),
    compared: Map<[Id; 2], bool>,
    Con(ConId),
    fn along_the_cases(&mut self, t: Tm, upto: Option<usize>) -> Val {
    fn among_cases(&self, cases: Tm, k: usize) -> usize {
    fn begin(&mut self, t: Tm, place: Place, met: Met) -> Result<Id, Id> {
    fn computes_the_type(&mut self, ty: Id, early: bool) -> Option<()> {
    fn end(&mut self, n: Id) {
    fn for_a_type(&self, early: bool) -> (Bound, u64) {
    fn forced(&mut self, ty: Val) -> Val {
    fn has_one_type(&mut self, c: ConId) -> bool {
    fn index(&self, n: Id) -> &Term {
    fn index_mut(&mut self, n: Id) -> &mut Term {
    fn is_unread(&self, ty: Id) -> bool {
    fn met_again(&mut self, n: Id, whole: bool, met: Met) {
    fn of_a_reference(&mut self, t: Tm) -> Option<Val> {
    fn one_type(&mut self, both: [Id; 2], early: bool) -> Option<bool> {
    fn part(&mut self, n: Id, k: usize) -> (Tm, Place) {
    fn shape_of(&mut self, t: Tm) -> (Shape, usize) {
    fn stays_unread(&mut self, ty: Id) {
    fn told(&mut self, n: Id) -> Val {
    fn type_at(&mut self, place: Place) -> Val {
    fn type_in_sight(&mut self, ty: Val) -> Option<Id> {
    glanced_at: Set<[Id; 2]>,
    Head,
    InAType,
    long_types: Vec<[Id; 2]>,
    Match,
    Normal,
    PartOf(Id, u32),
    parts: [u32; 2],
    parts: Vec<Id>,
    place: Place,
    Proj(Name),
    pub at_two_types: Vec<[Id; 2]>,
    pub const NONE: Id = Id(u32::MAX);
    pub fn at_one_type(&mut self, a: Id, b: Id) -> bool {
    pub fn comes_to(&mut self, form: Id, shape: Shape, parts: &[Id]) {
    pub fn has(&self, t: Tm) -> bool {
    pub fn ids(&self) -> impl Iterator<Item = Id> + use<> {
    pub fn is_built(&self, n: Id) -> bool {
    pub fn is_literal(&self, n: Id) -> bool {
    pub fn ix(self) -> usize {
    pub fn len(&self) -> usize {
    pub fn parts(&self, n: Id) -> &[Id] {
    pub fn projected(&mut self, record: Id, k: usize) {
    pub fn read(&mut self, v: Val, ty: Val) -> Id {
    pub fn reads_types(&mut self) -> bool {
    pub fn remade(&mut self, shape: Shape, parts: &[Tm], depth: u32) -> Tm {
    pub fn take(&mut self, t: Tm, place: Place, met: Met) -> Id {
    pub fn ty(&mut self, n: Id) -> Val {
    pub fn type_of(&mut self, n: Id) -> Option<Id> {
    pub fn type_of_part(&mut self, n: Id, k: usize) -> Val {
    pub fn val(&mut self, n: Id) -> Val {
    pub fn words(self, term: Tm) -> [u32; 2] {
    pub fn written(&mut self, v: Val, ty: Val) -> Tm {
    pub hides: Option<u64>,
    pub may_compute: bool,
    pub normal: Option<Id>,
    pub of: Option<Id>,
    pub order: Vec<Id>,
    pub root: Root,
    pub shape: Shape,
    pub tells: bool,
    pub term: Tm,
    pub too_long: Set<Id>,
    pub whole: bool,
    Rec(Labels),
    Rigid,
    spelled: Map<Tm, Id>,
    terms: Vec<Term>,
    ty: Val,
    type Output = Term;
    types: Map<Val, Id>,
    val: Val,
    Whole,
    Written,
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
#[derive(Clone, Copy)]
#[derive(Clone, Copy, PartialEq)]
#[derive(Clone, Copy, PartialEq)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
#[derive(Clone, Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! All are terms of one context, well typed and with no names of binders, so that two which are written alike are one node of the store.
//! The terms in sight, each at its type, with their parts.
/// How a term is built of its parts.
/// How a term is taken in.
/// The steps for a type while the cheap means last.
/// What is applied or projected, under all.
/// Where a term stands, which gives the type of one that does not tell it.
const AT_A_GLANCE: u64 = 2_000;
impl Cc<'_, '_, '_> {
impl Graph {
impl Id {
impl Shape {
impl std::ops::Index<Id> for Graph {
impl std::ops::IndexMut<Id> for Graph {
pub enum Met {
pub enum Place {
pub enum Root {
pub enum Shape {
pub struct Graph {
pub struct Id(pub u32);
pub struct Term {
use antt_values::{ConId, FIELDS, Labels, Lenv, Levels, Map, Name, Node, Set, Tag, Tm, Val, View};
use super::Cc;
use super::shares::Bound;
}
}
}
}
}
}
}
}
}
}
}
}
