









































                        (items.record(r)).map(|it| (&it.mentions, it.admission, true))
                        .map(|it| (&it.mentions, it.admission, it.body != DefBody::Withheld)),
                        all.push(held);
                        drop(opens);
                        put(&mut w.out, d.0);
                        self.give(over, held, &mut Vec::new());
                        w.out.push(part::NO_BODY);
                    "the kernel has not seen {item:?}"
                    (self.sent.write().expect(LOST)).has_typed(id, ty, &answer.cost);
                    (w.stated, w.holds) = (by_name, holds);
                    .reads
                    .retain(|it| over.items().name_of(it.0).is_some());
                    // (they go over first, since its body may name earlier items alone)
                    admission == Admission::Trusted || is_built_in(item) || self.trusting,
                    cost.peak_charged_bytes = cost.peak_charged_bytes.max(bytes);
                    cost.peak_store_bytes = cost.peak_store_bytes.max(bytes);
                    cost.steps = cost.steps.max(steps);
                    def(w, over, levels, (ty, body), rank);
                    head(w, ItemRef::Def(id));
                    head(w, ItemRef::Record(r.id));
                    head(w, own);
                    if let Some(Some(all)) = waits {
                    ItemRef::Data(x) => items.data(x).map(|it| (&it.mentions, it.admission, true)),
                    ItemRef::Def(d) => (items.def(d))
                    ItemRef::Record(r) => {
                    let cost = &mut answer.cost;
                    let mut opens = self.opens.write().expect(LOST);
                    let waits = face.map(|s| opens.entry(s).or_insert(Some(Vec::new())));
                    None,
                    return answer;
                    self.gifts.fetch_add(1, SeqCst);
                    self.judged(over, limits, how, levels, Statement::Holds { ty, tm }),
                    self.sent.write().expect(LOST).insert(ItemRef::Def(d), true);
                    self.took(self.unchecked(over, |w| {
                    self.trusts(id, sig);
                    w.data(over, sig);
                    w.its_face = seal.and_then(|it| it.0);
                    w.named.extend(mentions.iter().filter(|_| holds));
                    w.record(over, r);
                    }
                    }
                    } else {
                    }));
                (
                (held.into_iter().flatten()).for_each(|d| self.give(over, d, &mut symbols));
                (ItemRef::Def(DefId(id)), w.out)
                (None, answer)
                (None, answer)
                (over.items().def(d)).is_some_and(|it| it.body != DefBody::Withheld)
                (Some((ItemRef::Def(id), body != DefBody::Withheld)), answer)
                (Some((ItemRef::Record(r.id), true)), answer)
                (Some((own, true)), answer)
                )
                );
                // (a body that comes from here on is given later)
                // (a promise may have been kept at another text of the type than the kernel holds)
                // (each of the two checks is held to the limits)
                _ => None,
                answer
                assert!(
                body,
                def(w, over, &d.level_names, (d.ty, body), d.unfold_rank);
                give(w, over, kind, d, body);
                id,
                if !matches!(answer.said, Said::Limit(_)) {
                if answer.reads.iter().all(seen) {
                if holds && matches!(answer.said, Said::Yes) {
                if let (Some((face, held)), Said::Yes) = (seal, &answer.said) {
                if let Said::Yes = answer.said {
                if let Some((_, [steps, bytes])) = self.typed(d).filter(|it| it.0 == ty) =>
                if waits && matches!(answer.said, Said::Yes) {
                ItemRef::Def(d) if lacks(it) => Some((*d, over.items().def(*d)?)),
                let (mentions, admission, whole) = its.expect("it is held");
                let answer = self.checked(over, limits, |w| {
                let answer = self.checked(over, limits, |w| {
                let answer = self.checked(over, limits, |w| {
                let answer = self.judged(over, limits, (&[], false), levels, is_a_type);
                let body = if owed { DefBody::Withheld } else { d.body };
                let by_name = seal.and_then(|_| stated(over, ty, levels.len(), sent));
                let d = items.def(d).expect("it is held");
                let held = self.opens.write().expect(LOST).insert(s, None).flatten();
                let holds = body == DefBody::Withheld && name.ends_with(HOLDS) && !self.whole;
                let how = (&[][..], self.typed(d).is_some());
                let is_a_type = Statement::EqualTypes { a, b: a };
                let its = match item {
                let mut answer = self.checked(over, limits, |w| give(w, over, part::FITS, d, tm));
                let mut w = Writer::default();
                let owed = !whole && matches!(d.body, DefBody::Checked(_));
                let own = ItemRef::Data(id);
                let seal = (body == DefBody::Sealed).then(|| seal(over, ty)).flatten();
                let sent = |d| Some(self.typed(d)?.0);
                let waits = self.sent.read().expect(LOST).get(ItemRef::Def(d)) != Some(true);
                levels,
                mentions,
                met.insert(item, whole);
                name,
                new.push((item, met[&item]));
                None,
                put(&mut w.out, id);
                rank,
                return answer;
                return at_a_limit(Resource::Body, answer.reads, answer.cost);
                return first;
                self.gifts.fetch_add(1, SeqCst);
                self.judged(over, limits, (first, false), levels, statement),
                self.sent.write().expect(LOST).insert(ItemRef::Def(d), true);
                symbols.append(&mut w.symbols);
                ty,
                w.out.push(part::BUILT_IN);
                w.text(name);
                wanted.extend(mentions.iter().map(|it| (*it, false)));
                wanted.push((item, true));
                }
                }
                }
                }
                }
                }
                });
                });
                });
                };
            "bug in antt: the kernel refuses what needs no check; please report it"
            && !self.whole
            && let DefBody::Checked(tm) = *body
            && met.resource == Resource::Stack
            && name.ends_with(HOLDS)
            (answer.reads).extend(first.reads.into_iter().filter(|it| has.insert(*it)));
            (come.into_iter().map(|it| it.0).chain(due)).for_each(|d| self.given(over, d));
            (ItemRef::Def(d), ReadKind::Body) => {
            (new.into_iter()).for_each(|(it, whole)| sent.insert(it, whole));
            (new.iter()).for_each(|it| self.on_trust(w, over, *it));
            (self.due.lock().expect(LOST)).extend(lacks().then_some(d));
            ),
            *body = DefBody::Withheld;
            ..
            .def(d)
            .filter(|_| met.resource == Resource::Steps && !self.whole)
            .is_some_and(|it| it.level_names.len() <= levels)
            // (another thread may have given it its body just now)
            // (if this task sees every body that was read, the kernel has got the last one meanwhile)
            _ => over.items().name_of(it).is_some(),
            answer: Vec::new(),
            Asked::Data(id, sig) => {
            Asked::Def {
            Asked::Judge(first, levels, statement) => (
            Asked::Keep(d, levels, a, None) => {
            Asked::Keep(d, levels, ty, Some(tm)) | Asked::Pay(d, levels, ty, tm) => {
            Asked::Pay(d, _, ty, tm)
            Asked::Record(r) => {
            Asked::Written(part) => (None, self.checked(over, limits, |w| w.written(part))),
            bindings: Mutex::new(Vec::from_iter((0..).zip(NAMES).map(|(id, name)| {
            bytes: b.number()?,
            c.answer.shrink_to(1 << 16);
            c.w.give_back();
            copy: Default::default(),
            door: self.kernel.connect(),
            drop(alone);
            due: Mutex::default(),
            first.iter().for_each(|d| put(&mut w.out, d.0));
            gifts: AtomicU32::new(0),
            id,
            idle: Mutex::default(),
            if !matches!(answer.said, Said::Limit(it) if it.resource == Resource::Body) {
            if !matches!(first.said, Said::Yes) {
            if !matches!(self.opens.read().expect(LOST).get(&s), Some(None)) {
            if below_it_done {
            if come.is_empty() && !meanwhile {
            if let Said::Yes = said.said {
            ItemRef::Data(x) => w.data(over, &self.sigs.lock().expect(LOST)[&x]),
            ItemRef::Def(d) => {
            ItemRef::Record(r) => w.record(over, items.record(r).expect("it is held")),
            kernel,
            let (reads, cost) = (Vec::new(), TaskCost::default());
            let (reads, cost) = (Vec::new(), TaskCost::default());
            let (reads, cost) = (Vec::new(), TaskCost::default());
            let (table, id) = number(item);
            let come = Vec::from_iter(lacked.filter(|it| it.1.body.held().is_some()));
            let due = std::mem::take(&mut *self.due.lock().expect(LOST));
            let first = self.with_its_bodies(over, limits, asked);
            let gifts = self.gifts.load(SeqCst);
            let keep = Asked::Pay(id, levels, ty, tm);
            let kind = part::GIVE | part::ON_TRUST;
            let lacked = (answer.reads.iter()).filter_map(|(it, _)| match it {
            let lacks = |it: &ItemRef| self.sent.read().expect(LOST).get(*it) == Some(false);
            let meanwhile = answer.reads.iter().all(seen) && self.gifts.load(SeqCst) != gifts;
            let mut answer = self.asked(over, limits, asked);
            let mut answer = self.with_its_bodies(over, limits, keep);
            let mut has: Set<_> = answer.reads.iter().copied().collect();
            let mut sent = self.sent.write().expect(LOST);
            let said = Said::Limit(*limit);
            let said = Said::No("it names what is not there".into());
            let said = Said::No(format!("no answer: {why}"));
            let said = self.unchecked(over, |w| {
            let why = String::from_utf8_lossy(&c.answer);
            levels,
            limit: b.number()?,
            met.limit = over.stack().bytes() as u64;
            name,
            op.inspect(|k| put(&mut w.out, *k as u64));
            opens: RwLock::default(),
            put(&mut w.out, first.len() as u64);
            put(&mut w.out, id);
            put(&mut w.out, id);
            put(&mut w.out, number(to).1);
            ref mut body,
            resource: *LIMITS.get(b.byte()? as usize)?,
            return Answer { said, reads, cost };
            return Answer { said, reads, cost };
            return Answer { said, reads, cost };
            return answer;
            return at_a_limit(Resource::Memory, Vec::new(), TaskCost::default());
            return false;
            return w.text(name);
            return;
            return;
            return;
            said,
            Said::Limit(_)
            self.idle.lock().expect(LOST).push(c);
            self.sent.write().expect(LOST).insert(item, whole);
            self.stopped.get_or_init(|| limit);
            self.took(said);
            sending: Mutex::default(),
            sent: RwLock::default(),
            sigs: Mutex::default(),
            spare: Mutex::default(),
            Statement::Equal { ty, a, b } => (2, vec![a, b, ty]),
            Statement::EqualTypes { a, b } => (1, vec![a, b]),
            Statement::Holds { ty, tm } => (if in_two { 3 } else { 0 }, vec![ty, tm]),
            std::panic::resume_unwind(Box::new(*limit));
            std::panic::resume_unwind(Box::new(limit));
            steps: b.number()?,
            stopped: OnceLock::new(),
            symbols.append(&mut w.symbols);
            terms.iter().for_each(|t| w.term(*t));
            trusting: false,
            ty,
            w.named.extend(first.iter().map(|d| ItemRef::Def(**d)));
            w.nodes(over, terms.iter().copied());
            w.out.push(kind);
            w.out.push(op.map_or(part::LITERALS, |_| part::OPERATION));
            w.out.push(part::BUILT_IN);
            w.out.push(part::DEF + table);
            w.out.push(part::JUDGE);
            w.own = matches!(item, ItemRef::Data(_)).then_some(item);
            w.text(ext);
            w.texts(levels.iter().map(|it| &**it));
            w: Writer::nameless(),
            whole: false,
            yes,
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
            } => {
            } else if sent.get(item).is_none() && !met.contains_key(&item) {
            }))),
            });
            });
        && let Tm::PrfType(_) = ts.get(face)
        && ts.get(x) == Tm::Prf
        &self,
        &self,
        &self,
        &self.copy
        (_, Tm::Def(d, _)) => Some((None, d)),
        (answer.reads).retain(|it| Some(it.0) != new.map(|new| new.0) && !is_built_in(it.0));
        (c.w.holds, c.w.alone) = (false, false);
        (c.w.named).retain(|it| sent.get(*it).is_none() && Some(*it) != c.w.own);
        (c.w.own, c.w.its_face, c.w.stated) = (None, None, None);
        (crate::words::of_rent(met.bytes))
        (first, in_two): (&[DefId], bool),
        (over.terms()).for_each_reachable(&[body], |_, t| named.extend(item_in(t)));
        (Tm::CofSym(s), Tm::Def(d, _)) => Some((Some(s), d)),
        ))
        );
        *self.0[table as usize].get(id as usize)?
        *self.sent.read().expect(LOST).1.get(d.0 as usize)?
        .then_some(0)),
        // (after a no or a limit a door is not used again: it may have stopped before it had read all new names and levels)
        // (antt-judge alone counts memory as steps)
        // (it may be going over without its body just now)
        // (Most seals are never opened, so the kernel judges the body and does not keep it.)
        // (The built-in definitions go with the build.)
        // (The kernel forgets nothing, so what this task may name is tested here.)
        // (The kernel may hold a promised body that this task does not see.)
        0 => Said::Yes,
        1 => Said::Differ,
        2 => Said::No(String::from_utf8_lossy(b.bytes()?).into()),
        _ => None,
        _ => Said::Limit(ResourceLimitExceeded {
        all.resize(all.len().max(id as usize + 1), None);
        all[id as usize] = Some(whole);
        answer
        answer
        answer
        assert!(
        assert!(whole, "{LOST} ({})", String::from_utf8_lossy(&c.answer));
        bytes: 0,
        c
        c.answer.clear();
        c.w.named.clear();
        c.w.out.clear();
        c.w.symbols.clear();
        Client {
        Client { trusting, ..self }
        Client { whole, ..self }
        drop(alone);
        drop(self.sending.lock().expect(LOST));
        drop(sent);
        drop(sent);
        f.write_str("the kernel")
        if !whole && (c.w.alone || checks && c.answer.is_empty()) {
        if !whole && c.answer == b"the kernel has no room left" {
        if c.w.alone || matches!(answer.said, Said::Yes | Said::Differ) {
        if c.w.holds_a_blank || !c.w.named.iter().all(held) {
        if lacks() {
        if let (Some((item, whole)), Said::Yes) = (new, &answer.said) {
        if let Asked::Def {
        if let Said::Limit(limit) = answer.said {
        if let Said::Limit(limit) = answer.said {
        if let Said::Limit(met) = &mut answer.said
        if let Said::No(_) = said.said {
        if let Said::Yes = said.said {
        if let Some(limit) = self.stopped.get() {
        if let Some(limit) = self.stopped.get() {
        if NAMES.contains(&&**name) {
        if new.is_empty() {
        if wanted.is_empty() {
        let (items, (table, id)) = (over.items(), number(item));
        let (items, mut new, mut met) = (over.items(), Vec::new(), Map::new());
        let (kind, terms) = match statement {
        let (new, mut answer) = match asked {
        let (table, id) = number(item);
        let (table, id) = number(item);
        let all = &mut self.0[table as usize];
        let alone = self.alone(write);
        let alone = self.sending.lock().expect(LOST);
        let alone = self.sending.lock().expect(LOST);
        let answer = self.answered(over, self.written([u64::MAX; 2], write), false);
        let body = over.items().def(d).and_then(|it| it.body.held());
        let door = fresh.as_mut().unwrap_or(&mut c.door);
        let first = Vec::from_iter(first.iter().filter(|d| over.items().def(**d).is_some()));
        let head = |w: &mut Writer, item| {
        let held = |it: &ItemRef| Some(*it) == c.w.own || over.items().name_of(*it).is_some();
        let idle = self.idle.lock().expect(LOST).pop();
        let item = numbered(kind >> 2, b.number()?);
        let lacks = || self.sent.read().expect(LOST).get(ItemRef::Def(d)) == Some(false);
        let mut answer = answer(Bytes(&c.answer)).expect(LOST);
        let mut c = idle.unwrap_or_else(|| Connection {
        let mut c = self.written([limits.max_steps, limits.max_bytes], write);
        let mut fresh = c.w.alone.then(|| self.kernel.connect());
        let mut named = Vec::new();
        let mut symbols = std::mem::take(&mut c.w.symbols);
        let mut w = self.spare.lock().expect(LOST).pop().unwrap_or_default();
        let mut wanted = Vec::from_iter(wanted.map(|it| (it, false)));
        let name = items.name_of(item).expect("it is held");
        let out = w.afresh();
        let said = self.unchecked(over, write);
        let said = self.unchecked(over, |w| {
        let seen = |&(it, kind): &(ItemRef, ReadKind)| match (it, kind) {
        let sent = self.sent.read().expect(LOST);
        let sent = self.sent.read().expect(LOST);
        let Some(body) = body.filter(|_| lacks()) else {
        let trusting = true;
        let whole = door.exchange(&c.w.out, over.stack().floor(), &mut c.answer);
        let whole = true;
        let write = |w: &mut Writer| {
        let yes = matches!(answer.said, Said::Yes);
        levels: &[Arc<str>],
        limit: 0,
        limits: Limits,
        limits: Limits,
        loop {
        match item {
        out
        over.items()
        over: Showing<'_>,
        over: Showing<'_>,
        over: Showing<'_>,
        past = (a, past.1 + 1);
        peak_charged_bytes: b.number()?,
        peak_store_bytes: b.number()?,
        put(&mut c.w.out, bytes);
        put(&mut c.w.out, steps);
        put(&mut w.out, id);
        reads.push((item, [Interface, Body, Answer, Rank][kind as usize & 3]));
        resource,
        return None;
        return None;
        return None;
        self.1.resize(self.1.len().max(d.0 as usize + 1), None);
        self.1[d.0 as usize] = Some((ty, [cost.steps, cost.peak_charged_bytes]));
        self.alone(|w| give(w, over, part::GIVE | part::ON_TRUST, d, body))
        self.alone(|w| self.on_trust(w, over, item))
        self.answered(over, c, true)
        self.bindings.lock().expect(LOST).push((to, alone));
        self.bindings.lock().expect(LOST)[from..].to_vec()
        self.checked(over, limits, |w| {
        self.give(over, d, &mut Vec::new());
        self.idle.lock().expect(LOST).clear();
        self.insert(ItemRef::Def(d), false);
        self.send(over, [to].into_iter(), &mut Vec::new());
        self.send(over, c.w.named.drain(..), &mut symbols);
        self.send(over, named.into_iter(), symbols);
        self.sigs.lock().expect(LOST).insert(id, sig.clone());
        self.spare.lock().expect(LOST).push(w);
        self.took(said);
        self.took(said);
        self.with_its_bodies(over, limits, asked)
        statement: Statement,
        steps: b.number()?,
        steps: cost.steps,
        store_census: Vec::new(),
        symbols.retain(|it| Some(*it) != c.w.its_face);
        symbols: &mut Vec<DefId>,
        term = f;
        term = f;
        toil: (b.number::<u128>()?.checked_sub(1).map(|it| it as u64)).or((!matches!(
        true
        use ReadKind::{Answer, Body, Interface, Rank};
        w.out.push((part::DEF + table) | part::ON_TRUST);
        wanted: impl Iterator<Item = ItemRef>,
        while let Some((item, below_it_done)) = wanted.pop() {
        while let Some(s) = symbols.pop() {
        write(&mut c.w);
        write(&mut w);
        write: impl FnOnce(&mut Writer),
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
        } = asked
        })
        }),
        });
        });
        };
        };
        };
        };
        };
        };
    ) -> Answer {
    ) -> Answer {
    ) {
    /// [`Client::trusting_the_rest`]
    /// [`Client::whole`]
    /// `checks`: what the kernel cannot read is refused.
    /// `symbols` gets those that they name.
    /// Asks again as long as a body that the kernel lacked has come.
    /// definitions whose bodies were to be given before a task saw them
    /// For `antt-proved`, whose proof leaves out what came on trust: a definition that has its body goes over with it, to be checked and kept. It is sent no part 9, node 53 or judgment of kind 3.
    /// For a kernel that does not decide: what the session holds and this kernel did not admit goes over on trust.
    /// for parts that stand alone
    /// Gives `d` the body that this task sees, if the kernel lacks it. The kernel has judged that body, or it came in on trust.
    /// held while items go over on trust, so that each goes once
    /// how many bodies have been given; it moves before `sent` says so
    /// It has checked `ty`, the type of `d`, which will hold the body of a seal, at this cost.
    /// Of a frame that is not checked. If a limit stopped it, the kernel lacks a part of it, and is asked nothing more.
    /// Of a symbol: the definitions that hold the bodies of its seals. The kernel gets those bodies when a frame names the symbol (`None`: that has happened).
    /// Sends those of `wanted` that the kernel does not hold, after what they mention: they are built in, or came in on trust.
    /// To be handed to [`Client::took`], once no lock is held.
    Answer { said, reads, cost }
    answer: Vec<u8>,
    bindings: Mutex<Vec<(ItemRef, Vec<u8>)>>,
    copy: std::sync::OnceLock<Box<dyn std::any::Any + Send + Sync>>,
    door: Box<dyn Door>,
    due: Mutex<Vec<DefId>>,
    fn alone(&self, write: impl FnOnce(&mut Writer)) -> Vec<u8> {
    fn answered(&self, over: Showing<'_>, mut c: Connection, checks: bool) -> Answer {
    fn ask(&self, over: Showing<'_>, limits: Limits, mut asked: Asked<'_>) -> Answer {
    fn asked(&self, over: Showing<'_>, limits: Limits, asked: Asked<'_>) -> Answer {
    fn bindings(&self, from: usize) -> Vec<(ItemRef, Vec<u8>)> {
    fn binds(&self, over: Showing<'_>, ext: &str, op: Option<usize>, to: ItemRef) -> bool {
    fn checked(
    fn copy(&self) -> &std::sync::OnceLock<Box<dyn std::any::Any + Send + Sync>> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    fn get(&self, item: ItemRef) -> Option<bool> {
    fn gift(&self, over: Showing<'_>, d: DefId, body: TmId) -> Vec<u8> {
    fn give(&self, over: Showing<'_>, d: DefId, symbols: &mut Vec<DefId>) {
    fn given(&self, over: Showing<'_>, d: DefId) {
    fn has_typed(&mut self, d: DefId, ty: TmId, cost: &TaskCost) {
    fn insert(&mut self, item: ItemRef, whole: bool) {
    fn judged(
    fn of_its_limit(&self, met: ResourceLimitExceeded) -> Option<String> {
    fn on_trust(&self, w: &mut Writer, over: Showing<'_>, (item, whole): (ItemRef, bool)) {
    fn part(&self, over: Showing<'_>, item: (ItemRef, bool)) -> Vec<u8> {
    fn send(
    fn took(&self, answer: Answer) {
    fn trusts(&self, id: DataId, sig: &DataSig) {
    fn typed(&self, d: DefId) -> Option<(TmId, [u64; 2])> {
    fn unchecked(&self, over: Showing<'_>, write: impl FnOnce(&mut Writer)) -> Answer {
    fn with_its_bodies(&self, over: Showing<'_>, limits: Limits, asked: Asked<'_>) -> Answer {
    fn written(&self, [steps, bytes]: [u64; 2], write: impl FnOnce(&mut Writer)) -> Connection {
    found.map(|it| (base, d, it.1))
    gifts: AtomicU32,
    idle: Mutex<Vec<Connection>>,
    kernel: Box<K>,
    let cost = TaskCost {
    let found = [(its, 0), past].into_iter().find(|it| it.0 == base);
    let its = sent(d).filter(|_| {
    let mut past = (its, 0);
    let mut reads = Vec::new();
    let said = match b.byte()? {
    let said = Said::Limit(ResourceLimitExceeded {
    let Tm::Def(d, _) = ts.get(term) else {
    let Tm::SubTy(_, face, mut term) = ts.get(ty) else {
    let Tm::SubTy(base, _, mut term) = ts.get(ty) else {
    let ts = over.terms();
    let ts = over.terms();
    levels: usize,
    match (ts.get(face), ts.get(term)) {
    matches!(item, ItemRef::Def(d) if d.0 < BUILT_IN)
    opens: RwLock<Map<DefId, Option<Vec<DefId>>>>,
    over: Showing<'_>,
    pub fn of(kernel: Box<K>) -> Client<K> {
    pub fn whole(self) -> Client<K> {
    pub(super) fn trusting_the_rest(self) -> Client<K> {
    put(&mut w.out, d.0);
    sending: Mutex<()>,
    sent: impl Fn(DefId) -> Option<TmId>,
    sent: RwLock<Sent>,
    sigs: Mutex<Map<DataId, DataSig>>,
    Some(Answer { said, reads, cost })
    spare: Mutex<Vec<Writer>>,
    stopped: OnceLock<ResourceLimitExceeded>,
    trusting: bool,
    ty: TmId,
    w.nodes(over, [body].into_iter());
    w.out.push(kind);
    w.term(body);
    w: Writer,
    while let Some(kind) = b.byte() {
    while let Tm::App(f, _) = ts.get(term) {
    while let Tm::App(f, x) = ts.get(term)
    while let Tm::Pi(_, face, a) = ts.get(past.0)
    whole: bool,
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
    });
    })?;
    };
    };
    };
    };
    };
#[derive(Default)]
) -> Option<(TmId, DefId, u32)> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The elaborator's end.
/// `sent`: the type that the kernel holds.
/// If `ty` is the type of a seal whose term is a definition applied to proofs, and its base is that definition's type
/// Of the type of a sealed constant: its face, if that is one symbol, and the definition that holds its body.
/// The end of the name of a definition that holds the body of a seal.
/// What the kernel holds, and whether with its body: by table and id.
/// with or without its leading hypotheses: the base, the definition, and how many hypotheses were left off.
const HOLDS: &str = ".@unfolding";
const LOST: &str = "bug in antt: the kernel does not answer; please report it";
fn at_a_limit(resource: Resource, reads: Vec<(ItemRef, ReadKind)>, cost: TaskCost) -> Answer {
fn give(w: &mut Writer, over: Showing<'_>, kind: u8, d: DefId, body: TmId) {
fn is_built_in(item: ItemRef) -> bool {
fn seal(over: Showing<'_>, ty: TmId) -> Option<(Option<DefId>, DefId)> {
fn stated(
impl Sent {
impl<K: ?Sized> std::fmt::Debug for Client<K> {
impl<K: Kernel + ?Sized> Behind for Client<K> {
impl<K: Kernel + ?Sized> Client<K> {
impl<K: Kernel + ?Sized> Client<K> {
impl<K: Kernel + ?Sized> Client<K> {
impl<K: Kernel + ?Sized> Copies for Client<K> {
pub fn answer(mut b: Bytes<'_>) -> Option<Answer> {
pub struct Client<K: ?Sized> {
struct Connection {
struct Sent([Vec<Option<bool>>; 3], Vec<Option<(TmId, [u64; 2])>>);
use antt_terms::behind::{Answer, Asked, Behind, Copies, Said};
use antt_terms::data::DataSig;
use antt_terms::globals::{DefBody, ItemRef, Statement, TaskCost};
use antt_terms::prelude::{BUILT_IN, NAMES};
use antt_terms::published::Showing;
use antt_terms::store::{Limits, Resource, ResourceLimitExceeded};
use antt_terms::syntax::{DataId, DefId, Tm, TmId};
use antt_terms::trace::ReadKind;
use antt_terms::trust::Admission;
use crate::hashed::Set;
use std::sync::atomic::{AtomicU32, Ordering::SeqCst};
use std::sync::{Arc, Mutex, OnceLock, RwLock};
use super::write::{Writer, def, item_in};
use super::{Bytes, Door, Kernel, LIMITS, Map, number, numbered, part, put};
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
