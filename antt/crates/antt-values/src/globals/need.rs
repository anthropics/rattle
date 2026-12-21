




























































                    0 => Body::Defined(nodes.term(&mut b, nodes.root(r)?)),
                    3 => _ = self.put_symbol(outer, rank, ty, mentions),
                    5 | WITHHELD => Body::Withheld(form == WITHHELD),
                    _ => [Body::Axiom, Body::Sealed, Body::Late][usize::from(form / 2)],
                    _ => _ = self.put_def(outer, (levels, rank), ty, body, mentions),
                *all = (seen, Rows::new().into());
                *taken += 1;
                .expect("the body of a definition is a part");
                // (it may have been taken back since)
                // (of a seal, not what it hides)
                doms: terms(nodes, b, types),
                drop(b);
                g.give(g.name_def(outer), body, mentions);
                g.give(g.name_def(outer), body, mentions);
                g.terms.build(&mut self.lasting).mk(node)
                given(m).unwrap_or(Given::Not)
                head.2 = WITHHELD;
                head.3 = nodes.root(r)?;
                indices: terms(nodes, b, indices),
                let (body, mentions) = (nodes.term(&mut b, head.3), nodes.mentions(g, &mut b, &[]));
                let (body, mentions) = (nodes.term(&mut b, root), nodes.mentions(g, &mut b, &[]));
                let (levels, rank, form, first) = head;
                let body = match form {
                let mentions = [&shown[..], &[]].map(|under| nodes.mentions(g, &mut b, under));
                let put = |_: &mut Self, x: u32| at[at.len() - 1 - x as usize];
                let root = nodes.root(r)?;
                let shown = nodes.shown(first, form == 2);
                let t = self.substitute(inner, &put);
                let ty = nodes.term(&mut b, first);
                m.install(part).expect("the body of a definition is a part");
                m.shapes = Shapes::new();
                match form {
                names: names[..].into(),
                next = m.aside.as_deref_mut();
                nodes.build(g, &mut b, None);
                nodes.build(g, &mut b, None);
                nodes.build(g, &mut b, None);
                nodes.only(head.3);
                nodes.only(head.3);
                return Ok(());
                return Ok(());
                return Ok(());
                self.install(&part).expect("a binding is a part");
                self.lasting(t, kept, mentions)
                self.need.spare.push(nodes);
                self.need.spare.push(nodes);
                self.need.spare.push(nodes);
                Some((r.u32()?, r.list(|r| nodes.root(r))?)),
                sort: *sort,
                tele(nodes, b, r)?,
                want(head.2 == 0, CUT.0)?;
                }
                };
            !g.terms.hole(new),
            "a blank stands in a term that is to last"
            && (self.loading(|m, s| m.take_in(s.item(0, outer), true))).is_ok()
            && def.body == Body::Late
            && def.gift.swap(0, Relaxed) != 0
            && let Some(wider) = Tied::new(self.1.0.clone(), less)
            && self.asking(move |_, s| s.has_holes(outer))
            && self.is_an_axiom(d)
            (0, _) => Ok(((Vec::new(), vec![nodes.root(r)?]), None)),
            (Body::Defined(_), Some(t)) => Body::Defined(t),
            (Body::Defined(t), _) => ([ty; 2], Some(t)),
            (Body::Sealed, Node::Sub(a, face, u)) => ([a, face], Some(u)),
            (done, m.audit.spoiled)
            (self.0, self.2) = (Some(wider), less);
            )),
            1 => {
            1 if body_alone => {
            2 => Decl::Data(Box::new(data(g, &mut b, &mut nodes, r, DataId(own.0))?)),
            3 => Decl::Record(Box::new(record(g, &mut b, &mut nodes, r)?)),
            4 => {
            _ => !matches!(given, Given::Body(_)),
            _ => ([ty; 2], None),
            _ => 1,
            _ => body,
            _ => Held::NONE,
            _ => None,
            _ => Ok((
            _ => return Err(CUT),
            _ => self.data_id(id).0,
            _ => self.lasting_over(t, |m, c| m.lasting(c, kept, mentions)),
            _ => self.named(by, id).0,
            _ if g.terms.children(t).is_empty() => t,
            _ if kind == 2 && id == outer => own.0,
            body,
            Body::Axiom => false,
            Body::Late => true,
            Body::Sealed => held::face_of(g, &mut self.lasting, ty),
            boundary: terms(nodes, b, faces).as_chunks().0.into(),
            decl,
            decl: Decl::Def(def),
            decl: Decl::Symbol(held::symbol(g, rank, bound)),
            def.native.store(op, Relaxed);
            dims: (names.len() - fields.len()) as u32,
            face,
            fields: fields.iter().map(field).collect(),
            flags: flags(&nodes, own.0),
            flags: SYM,
            flags: SYM,
            for part in self.asking(|_, s| s.bindings(*taken)) {
            g.bound[x as usize].get_or_init(|| sort);
            g.item(id).outer.store(outer, Relaxed);
            g.new_id().0
            g.stand(ItemId(id));
            gift: Default::default(),
            head = (r.parameters()?, r.wide()?, r.u8()?, nodes.root(r)?);
            if all.0 < seen {
            if body_alone {
            indices: terms(nodes, b, indices),
            Late::Given(part) => {
            Late::Never => Given::Never,
            Late::NotYet => Given::Not,
            let (outer, name) = (r.u32()?, r.bytes()?);
            let done = work(m);
            let id = all.position(|it| it[0].as_bytes() == name).ok_or(CUT)? as u32;
            let mut all = g.lasted.lock().unwrap_or_else(PoisonError::into_inner);
            let mut all = text::BUILT_IN.iter();
            let mut next = Some(&mut *self);
            let mut taken = g.bindings.0.lock().unwrap_or_else(PoisonError::into_inner);
            let sort = self.data_id(r.u32()?);
            levels,
            m.begin(limits.steps, limits.bytes, limits.floor);
            m.begin_again(limits.steps, limits.floor);
            m.bind_more();
            m.meter.begin(u64::MAX, limits.floor);
            m.need.felt = None;
            m.tell_the_audit();
            mentions,
            mentions,
            mentions,
            names: names[..].into(),
            native: natives.get(&outer).copied().unwrap_or(0).into(),
            native::operation(x, r.uint()?).ok_or(No("a binding"))?,
            Node::Both(first, _) => self.lasting(first, kept, mentions),
            Node::Char(_) => literal(Extension::Char),
            Node::Con(c, _) => Some(g.con(c).data.0 | LITERAL),
            Node::Elim(d, ..) => Some(d.0 | ELIMINATED),
            Node::Moved(inner, at) => {
            Node::Nat(_) | Node::Big(_) => literal(Extension::Nat),
            Node::Nat(_) | Node::Big(_) | Node::Char(_) | Node::Str(_) => {
            Node::PathCon(c, _) => Some(g.con(c).data.0),
            Node::Record(RecId(id), _) | Node::Data(DataId(id), ..) => Some(id),
            Node::Str(_) => literal(Extension::String),
            Node::Sym(SymId(id)) => Some(id),
            None => Field::Ext(nodes.term(b, types[0])),
            outer: outer.into(),
            outer: outer.into(),
            outer: outer.into(),
            r.u32()?,
            rank,
            return given(self).unwrap_or(Given::Not);
            return Given::Never;
            return given;
            return it;
            return ItemId(self.g.name_def(outer).0);
            return known;
            return Ok(());
            return Ok(());
            return self.take_binding(kind, r);
            return Tm(known as u32);
            seen = *taken;
            self.0 = None;
            self.0 = Tied::new(self.1.0.clone(), self.2);
            self.0.withdrawn.fetch_add(1, Relaxed);
            self.lasting(t, &mut kept, &mut mentions[0]);
            self.of_items.lasted = (all.0 == seen).then(|| all.1.clone());
            self.reads.note(Read::Native, d.0);
            self.take_in(part, true)
            Some((sort, indices)) => Field::Rec {
            sort: *sort,
            tag::COFSYM => self.symbol_id(id).0,
            tag::DEF => self.def_id(id).0,
            tag::DEF | tag::COFSYM => 0,
            tag::DEF | tag::COFSYM | tag::RECORDTY => self.named(by, id).0,
            tag::RECORDTY => 2,
            tag::RECORDTY => self.record_id(id).0,
            ty,
            u32::MAX
            while let Some(m) = next {
            work(m)
            work(m)
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            } else if head.2 == 0 && nodes.beside(head.3) > LARGE {
            },
        !self.def_row(d).sealed()
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        (_, _) = (r.u8()?, r.u32()?);
        (d, self.g.new_cons(d, std::iter::repeat_n(0, cons)))
        (levels, rank): (u32, u128),
        );
        );
        // (a late body may be taken back, and a missing one may come)
        // (of a definition: levels, rank, form, and the root that comes first; a large body is left until it is opened)
        // (the source may have come to give the type alone)
        // (twice its bytes, of 32 GiB)
        // an eighth of the address space, in words of four bytes
        all
        all.build(self.g, &mut self.out(), None);
        all.dedup();
        all.name(|by, id| match by {
        all.read(&mut self.out(), &mut Reader(nodes))?;
        all.retain(|&d| matches!(&self.g.item(d).decl, Decl::Def(it) if it.body == Body::Axiom));
        all.sort_unstable();
        all.sort_unstable();
        ask: impl FnOnce(&mut Self, &dyn Source) -> T,
        assert!(
        assert!(g.rules.set(rules).is_ok());
        body: Body,
        Con {
        ConId(self.g.data(data).first_con.0 + k)
        cons,
        d
        d
        d
        data::install(g, &mut self.lasting, meter, own);
        derived: Default::default(),
        derived: Default::default(),
        done
        done
        drop(b);
        fields: terms(nodes, b, &fields),
        first_con,
        for t in interface {
        g.put(id, item);
        g.put(ItemId(d.0), item);
        g.put(own, item);
        g.stand(id);
        g.stand(own);
        given
        id
        if !self.asking(|_, s| s.bindings(seen)).is_empty() {
        if !self.of_items.begin(seen + g.withdrawn.load(Relaxed)) {
        if by == tag::DEF {
        if kind == 0 {
        if kind == 1 {
        if kind == 6 {
        if less < self.2
        if let Body::Withheld(_) = self.g.def(d).body {
        if let known @ 1.. = kept.get([t.0.into()]) {
        if let Some(Decl::Def(def)) = g.loaded(g.name_def(outer).0).map(|it| &it.decl) {
        if let Some(Decl::Def(def)) = item.map(|it| &it.decl)
        if let Some(Decl::Def(it)) = self.g.loaded(d.0).map(|it| &it.decl) {
        if let Some(given) = given(self) {
        if let Some(known) = self.g.standing(table, outer) {
        if matches!(kind, 0 | 6 | 7) {
        if self.0.is_none() {
        if self.g.bound.iter().any(|it| it.get() == Some(&d)) {
        if self.g.def(d).body == Body::Axiom {
        if self.g.def(d).body == Body::Withheld(true)
        if self.of_items.lasted.is_none() {
        if spoiled {
        indices: terms(nodes, b, &indices),
        kept.put([t.0.into()], new.0.into());
        labels: b.labels(&labels),
        Lent::with(self, |m| &mut m.need.source, ask)
        let (done, spoiled) = m.with(|m| Lent::lend(m, |m| &mut m.need.source, source, work));
        let (g, d) = (self.g, self.g.name_def(outer));
        let (g, id) = (self.g, self.g.new_id());
        let (g, mut seen) = (self.g, self.need.bound);
        let (g, node) = (self.g, self.node(t));
        let (g, r) = (self.g, &mut Reader(part));
        let (interface, hidden) = match (body, self.node(ty)) {
        let (op, outer) = (
        let (outer, mut nodes) = (r.u32()?, self.need.spare.pop().unwrap_or_default());
        let (r, mut nodes) = (&mut Reader(part), self.need.spare.pop().unwrap_or_default());
        let (sort, indices) = (r.u32()?, r.list(|r| nodes.root(r))?);
        let body = match (body, hidden) {
        let bound = self.lasting(bound, &mut Exact::new(), &mut mentions);
        let d = DataId(self.g.new_named(outer).0);
        let d = DataId(self.looked_at(tag::DATATY, outer));
        let d = self.def_id(outer);
        let data = self.data_id(data);
        let decl = match kind {
        let def = Def {
        let done = self.task_kept(source, limits, work);
        let face = match body {
        let field = |((names, types), rec): &(Named, Option<(u32, Vec<_>)>)| match rec {
        let fields = r.list(|r| match (r.u8()?, names.push(b.name(r.bytes()?))) {
        let g = Globals::new(1 << (address_space() / 32).clamp(1 << 20, 1 << 31).ilog2());
        let g = self.g;
        let given = self.given_so_far(d);
        let given = |m: &Self| m.g.def(d).given().map(|it| Given::Body(it.0));
        let hidden = hidden.map(|t| self.lasting(t, &mut kept, &mut mentions[1]));
        let id = self.named(by, outer).0;
        let item = (self.0.standing(0, outer)).and_then(|id| self.0.loaded(id.0));
        let item = Item {
        let item = Item {
        let item = Item {
        let kind = r.u8()? % 16;
        let less = (limits.bytes.saturating_sub(1).leading_zeros()).saturating_sub(30);
        let literal = |x| g.sort_of(x).map(|d| d.0 | LITERAL);
        let loaded = self.loading(|m, s| m.install(s.item(table, outer)));
        let m = (self.0.as_mut()).unwrap_or_else(|| limit(Limit::Memory));
        let made = terms(&mut all, &mut self.out(), roots).into_vec();
        let mentions = [nodes.mentions(g, &mut b, &[]), List(0)];
        let mentions = [self.tidy(mentions), List(0)];
        let mentions = mentions.map(|it| self.tidy(it));
        let meter = &mut self.meter.for_all(Some(part.len()));
        let mut all = self.need.spare.pop().unwrap_or_default();
        let mut all = Vec::from_iter(all.into_iter().map(|d| self.outer_id(d).1));
        let mut all = Vec::from_iter(self.reads.bodies());
        let mut b = g.terms.build(&mut self.lasting);
        let mut head = (0, 0, 0, 0);
        let mut kept = Exact::new();
        let mut mentions = Vec::new();
        let mut mentions: [Vec<u32>; 2] = Default::default();
        let mut names = Vec::new();
        let mut natives = g.natives.0.write().unwrap_or_else(PoisonError::into_inner);
        let natives = g.natives.0.read().unwrap_or_else(PoisonError::into_inner);
        let new = match node {
        let outer = self.g.outer(ItemId(d.0)).1;
        let outer = self.outer_id(d.0).1;
        let outer = self.outer_id(d.0).1;
        let own = ItemId(if matches!(kind, 2 | 3) {
        let rules = kan::start(&g, &mut Pen::default());
        let said = rest(self, &mut nodes, r);
        let table = match by {
        let ty = self.lasting(ty, &mut kept, &mut mentions[1]);
        let work = |m: &mut Machine<'_>| {
        let x = extension(r.bytes()?).ok_or(CUT)?;
        levels,
        levels,
        limits: Limits,
        limits: Limits,
        limits: Limits,
        loaded.unwrap_or_else(|_| panic!("item {outer} of table {table} is no part"));
        mentions.extend(match node {
        mentions: [List; 2],
        names.extend(r.list(|r| Ok(b.name(r.bytes()?)))?);
        names: names.into(),
        names: names.into(),
        names: names.into(),
        natives.insert(outer, op);
        new
        nodes.name(|by, id| match by {
        nodes.read(&mut g.terms.build(&mut self.lasting), r)?;
        nodes.read(&mut self.out(), r)?;
        Ok(())
        Ok(())
        Ok((names, fields, sort, indices, r.list(|r| nodes.root(r))?))
        Ok(made)
        outer: u32,
        params: terms(nodes, b, &params),
        params: terms(nodes, b, &params),
        part: &[u8],
        RecId(self.looked_at(tag::RECORDTY, outer))
        rest: impl FnOnce(&mut Self, &mut Nodes, &mut Reader) -> Res,
        said
        self.0.is_some()
        self.0.iter_mut().for_each(|it| it.with(|m| m.rest()));
        self.0.terms.lasting()
        self.asking(move |_, s| s.may_be_named(outer))
        self.audit.declares_data = true;
        self.g.def(d)
        self.g.name_def(outer)
        self.g.outer(ItemId(item))
        self.g.standing(table, outer).expect("loaded")
        self.has_room();
        self.install(part).expect("a definition is a part");
        self.lasting(t, &mut Exact::new(), &mut Vec::new())
        self.lent(source, |m| {
        self.lent(source, |m| {
        self.load(0, self.g.outer(ItemId(d.0)).1);
        self.load(table, outer);
        self.loading(ask)
        self.loading(|m, s| match s.late(outer) {
        self.meter.probe();
        self.meter.probe();
        self.need.bound = seen;
        self.need.felt = it;
        self.need.felt.take()
        self.need.spare.push(all);
        self.need.spare.push(nodes);
        self.need.spare.push(nodes);
        self.need.told += 1;
        self.need.told += u64::from(match self.g.def(d).body {
        self.put_def(outer, (levels, rank), ty, body, mentions)
        self.put_symbol(outer, rank, bound, mentions)
        self.reads.note(Read::Interface, id);
        self.reads.since(self.g, each);
        self.rest();
        self.spare.retain(|it| !it.holds_much());
        self.spare.truncate(4);
        self.take_in(part, false)
        self.terms.build(&mut self.lasting).list(&all)
        Session(Arc::new(g))
        sorts: sorts.into_iter().map(sort).collect(),
        source: &dyn Source,
        source: &dyn Source,
        source: &dyn Source,
        source: &dyn Source,
        SymId(g.standing(0, outer).expect("it stands").0)
        SymId(self.looked_at(tag::COFSYM, outer))
        true
        ty: Tm,
        universe,
        universe,
        work: impl for<'h> FnOnce(&mut Machine<'h>) -> T,
        work: impl for<'h> FnOnce(&mut Machine<'h>) -> T,
        work: impl for<'h> FnOnce(&mut Machine<'h>) -> T,
        work: impl for<'h> FnOnce(&mut Machine<'h>) -> T,
        Worker(None, session.clone(), 5)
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
        } else {
        })
        })
        })
        });
        });
        });
        });
        });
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
    #[cold]
    #[inline]
    ) -> DefId {
    ) -> Res {
    ) -> T {
    ) -> T {
    ) -> T {
    ) -> T {
    ) -> T {
    /// `body_alone`: of a definition that was loaded without it.
    /// A definition that this task has made, which may be named from now on. Its terms are closed and hold no blank.
    /// A definition, as a later task would load it, and its body at once.
    /// A definition, which is loaded now if it has not been.
    /// A limit that is no one's own allowance, if one has been caught since this was last asked: what has been found may turn on it.
    /// a limit that was caught, of those that are no one's own allowance
    /// a part of tag 20
    /// A task: all values, blanks and terms of the one before are gone. Limits unwind up to `Machine::catch`, or
    /// A term with no blank, for later tasks.
    /// After `task_kept`, of the same source, if no blank has been made: values, terms, what was found and what was read
    /// alone: it has a body, which `late` gives.
    /// As `admit`, of a symbol with this bound.
    /// False: the address space for a task, some ten megabytes at first, is not to be had.
    /// For an item or a body, which is the same for all who get it.
    /// Gives back what a large task has held.
    /// how many bindings it has seen taken in
    /// How many words its items hold.
    /// how often it was told what may be otherwise for another task
    /// Ids by which the faces of a data declaration name it before it is admitted. Only the writer reads them.
    /// is needed. No task is charged for it.
    /// It has no body because its text has holes, and may compute when they are filled.
    /// It is not private to another module, nor a function of a `where` block.
    /// Of a definition that does not unfold: it stands by its type until its holes are filled.
    /// One part (tag 1 to 3, with or without 16), whose names and levels count from 0. A definition may be of kind 5, a type
    /// Puts back what `felt` gave before an audit, on whose limits nothing turns.
    /// stay, and the bytes count on. The steps begin anew.
    /// Takes in a part on trust: an item, a body or a binding. What it names is loaded from the source as far as that
    /// Terms with free variables from `nodes` of the wire, where tag 51 is a blank: those of these numbers.
    /// The axioms whose bodies the task has asked for, by their ids on the wire.
    /// The bindings from number `from` on: parts of tag 0, 6 or 7.
    /// The body that came late for this definition is withdrawn: it is asked for again.
    /// The definition of this id on the wire. Nothing is loaded or read.
    /// The item that a node of this tag names, as far loaded as a reference needs.
    /// The same, and all that it has made stays for `go_on`, until `rest` or the next task.
    /// The table and id on the wire.
    /// The term as it would be loaded, in the table that lasts.
    /// through this call if they are met before the work begins (`limit::caught`).
    /// What `rest` says of a part's nodes, as they are read, and of what follows them.
    /// What the task has read since it was last asked, as on the wire: table × 4 + kind, and the id.
    /// What this task takes a late body for.
    bound: usize,
    fn bind_more(&mut self) {
    fn bindings(&self, from: usize) -> Vec<Vec<u8>>;
    fn given_so_far(&mut self, d: DefId) -> Given {
    fn has_holes(&self, def: u32) -> bool;
    fn item(&self, table: u8, id: u32) -> &[u8];
    fn lasting(&mut self, t: Tm, kept: &mut Exact<1>, mentions: &mut Vec<u32>) -> Tm {
    fn late(&self, def: u32) -> Late<'_>;
    fn lent<T>(
    fn load(&mut self, table: u8, outer: u32) {
    fn loading<T: 'static>(&mut self, ask: impl FnOnce(&mut Self, &dyn Source) -> T) -> T {
    fn looked_at(&mut self, by: u8, outer: u32) -> u32 {
    fn may_be_named(&self, _def: u32) -> bool {
    fn named(&mut self, by: u8, outer: u32) -> ItemId {
    fn put_def(
    fn put_symbol(&mut self, outer: u32, rank: u128, bound: Tm, mentions: [List; 2]) -> SymId {
    fn take_binding(&mut self, kind: u8, r: &mut Reader) -> Res {
    fn take_in(&mut self, part: &[u8], body_alone: bool) -> Res {
    fn tidy(&mut self, mut all: Vec<u32>) -> List {
    Given(&'a [u8]),
    let ((names, params), (labels, fields)) = (tele(nodes, b, r)?, tele(nodes, b, r)?);
    let (levels, universe) = (r.parameters()?, r.level(b)?);
    let (levels, universe, (names, params)) = (r.parameters()?, r.level(b)?, tele(nodes, b, r)?);
    let all = r.list(|r| Ok((b.name(r.bytes()?), nodes.root(r)?)))?;
    let another = |(by, id)| matches!(by, tag::DEF | tag::COFSYM) || id != own;
    let con = |(names, fields, sort, indices, faces): &(Vec<Name>, Vec<_>, u32, Vec<_>, Vec<_>)| {
    let cons = cons.iter().map(con).collect();
    let cons = r.list(|r| {
    let first_con = g.new_cons(id, cons.iter().map(|c| c.1.len() as u32));
    let sort = |(names, indices): Named| Sort {
    let sorts = r.list(|r| tele(nodes, b, r))?;
    Never,
    nodes.build(g, b, None);
    nodes.build(g, b, Some((id.0, first_con)));
    NotYet,
    Ok(all.into_iter().unzip())
    Ok(Data {
    Ok(Record {
    pub bytes: u64,
    pub floor: usize,
    pub fn admit(&mut self, outer: u32, levels: u32, rank: u128, ty: Tm, body: Body) -> DefId {
    pub fn admit_symbol(&mut self, outer: u32, rank: u128, bound: Tm) -> SymId {
    pub fn con_id(&mut self, data: u32, k: u32) -> ConId {
    pub fn data_id(&mut self, outer: u32) -> DataId {
    pub fn def_id(&mut self, outer: u32) -> DefId {
    pub fn felt(&mut self) -> Option<Limit> {
    pub fn felt_again(&mut self, it: Option<Limit>) {
    pub fn found_wanting(&mut self) -> Vec<u32> {
    pub fn go_on<T>(
    pub fn has_room(&mut self) -> bool {
    pub fn install(&mut self, part: &[u8]) -> Res {
    pub fn install_whole(&mut self, outer: u32, part: &[u8]) -> DefId {
    pub fn keep_term(&mut self, t: Tm) -> Tm {
    pub fn lacks_its_body(&mut self, d: DefId) -> bool {
    pub fn new() -> Session {
    pub fn new(session: &Session) -> Worker {
    pub fn outer_id(&self, item: u32) -> (u8, u32) {
    pub fn reads_so_far(&mut self, each: impl FnMut(u8, u32)) {
    pub fn record_id(&mut self, outer: u32) -> RecId {
    pub fn reserve_data(&mut self, outer: u32, cons: usize) -> (DataId, ConId) {
    pub fn rest(&mut self) {
    pub fn symbol_id(&mut self, outer: u32) -> SymId {
    pub fn take_back(&self, outer: u32) {
    pub fn task<T>(
    pub fn task_kept<T>(
    pub fn terms_from(&mut self, nodes: &[u8], roots: &[u32]) -> Res<Vec<Tm>> {
    pub fn words(&self) -> usize {
    pub steps: u64,
    pub(crate) felt: Option<Limit>,
    pub(crate) fn may_be_named(&mut self, d: DefId) -> bool {
    pub(crate) fn rest(&mut self) {
    pub(crate) told: u64,
    pub(super) fn asking<T: 'static>(
    pub(super) fn def(&mut self, d: DefId) -> &'h Def {
    pub(super) fn given_now(&mut self, d: DefId) -> Given {
    pub(super) fn holds_read(
    roots.iter().map(|&k| nodes.term(b, k)).collect()
    source: Lent,
    spare: Vec<Nodes>,
    u8::from(nodes.has_literals() || nodes.references().any(another)) * SYM
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
    })?;
    };
    };
#[derive(Clone)]
#[derive(Clone, Copy)]
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The items of a session, which threads share and load as they need them, and what a thread elaborates with.
/// From so many nodes on a body is not loaded with its type; the form of such a definition, which is not the wire's.
/// Names with the numbers of their types' nodes.
/// Of a declaration: `SYM`, if it names another item or a literal. It goes by the declaration's own text, since no read is noted for it.
/// One for a run.
/// One for a thread. Its machine has the room of the largest task so far: so many halvings less than the most.
/// Steps of the wire, bytes of values, and the lowest address of the stack that may be used (0: none).
/// What comes of asking for the body of a definition that was loaded without one.
/// Where items come from. Tables: 0 definitions and symbols, 1 data, 2 records.
const LARGE: usize = 24;
const WITHHELD: u8 = u8::MAX;
fn data(g: &Globals, b: &mut Builder, nodes: &mut Nodes, r: &mut Reader, id: DataId) -> Res<Data> {
fn flags(nodes: &Nodes, own: u32) -> u8 {
fn record(g: &Globals, b: &mut Builder, nodes: &mut Nodes, r: &mut Reader) -> Res<Record> {
fn tele(nodes: &Nodes, b: &mut Builder, r: &mut Reader) -> Res<Named> {
fn terms(nodes: &mut Nodes, b: &mut Builder, roots: &[u32]) -> Tele {
impl Need {
impl Session {
impl Worker {
impl<'h> Machine<'h> {
pub enum Late<'a> {
pub struct Limits {
pub struct Need {
pub struct Session(Arc<Globals>);
pub struct Worker(Option<Tied>, Session, u32);
pub trait Source {
type Named = (Vec<Name>, Vec<u32>);
use crate::held::Held;
use crate::limit::{Limit, No, Res, limit, want};
use crate::load::{CUT, Nodes, Reader, extension};
use crate::machine::Exact;
use crate::machine::Machine;
use crate::raw::{Lent, Tied, address_space};
use crate::reads::{ELIMINATED, LITERAL, Read};
use crate::shape::Shapes;
use crate::term::{Builder, List, Name, Node, Pen, SYM, Tm, tag};
use crate::{data, held, kan, native, text};
use std::sync::atomic::Ordering::Relaxed;
use std::sync::{Arc, PoisonError};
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
