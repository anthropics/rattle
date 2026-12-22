























































                    (self.under(around, Stands::Value(value, around)), depth)
                    .all(|it| matches!(ts.get(*it), Tm::I0 | Tm::I1)) =>
                    .iter()
                    Face::Diag { lo, hi } => [1, lo, hi],
                    Face::End { dim, end } => [0, dim, u32::from(end)],
                    let before = std::mem::replace(&mut self.put_in, true);
                    let digest = self.term(value, (there, depth));
                    out.str(names.ext_name(lit.ext));
                    out.string(&lit.bytes);
                    record.u32(depth - 1 - outside);
                    record.u8(1);
                    return digest;
                    return true;
                    self.put_in = before;
                (_, 0) => inner,
                (Tm::Let(_, _, value, _), 1) => {
                _ => (!boundary).then(|| self.the_one_row(part, inner)).flatten(),
                _ => (self.under(inner.0, Stands::Bound(inner.1)), inner.1 + 1),
                continue;
                if [r, s]
                if matches!(self.source.ts.get(t), Tm::Var(i) if i.0 == index) {
                known: Map::new(),
                let (sort, con) = names.con_key(c);
                let (sort, con) = names.con_key(c);
                let [kind, a, b] = match face {
                let inner = self.under(around, Stands::Value(value, around));
                let x = self.term(x, (around, depth));
                loose: Map::new(),
                m.term(t);
                m.u32(a);
                m.u32(b);
                m.u32(kind);
                named: Set::new(),
                node,
                numbers: Map::new(),
                out.each([a, b]);
                out.each([a, d, u]);
                out.each([a, u]);
                out.each([f, u]);
                out.fields(ts, fs);
                out.fields(ts, fs);
                out.levels(ts, ls);
                out.levels(ts, ls);
                out.levels(ts, ls);
                out.levels(ts, ls);
                out.levels(ts, ls);
                out.run(ts, args);
                out.str(&(self.rename)(&names.def_name(d)));
                out.str(&(self.rename)(&names.def_name(d)));
                out.str(&con);
                out.str(&con);
                out.str(&names.record_name(r));
                out.str(&names.sort_name(s));
                out.str(&names.sort_name(s));
                out.str(&sort);
                out.str(&sort);
                out.str(&ts.name_str(f));
                out.term(b);
                out.term(u);
                out.u32(i.0);
                out.u32(m.0);
                out.u8(1);
                out.u8(10);
                out.u8(11);
                out.u8(12);
                out.u8(13);
                out.u8(14);
                out.u8(15);
                out.u8(16);
                out.u8(17);
                out.u8(2);
                out.u8(3);
                out.u8(4);
                out.u8(5);
                out.u8(52);
                out.u8(53);
                out.u8(6);
                out.u8(7);
                out.u8(8);
                out.u8(9);
                put_in: false,
                return digest;
                return None;
                return self.applied((t, f), (around, depth), x);
                return self.row(face, row, at);
                return self.term(body, (inner, depth));
                return self.term(ts.add(Tm::CofBot), (around, depth));
                return self.term(ts.add(Tm::CofTop), (around, depth));
                rows: vec![(0, Stands::Bound(0))],
                self.known.insert(t, record.digest(&self.known));
                self.source.ts.push_children_under(t, index, &mut todo);
                self.steps.step();
                source: self.source,
                Stands::Argument(x, there, _) => return self.term(x, (there, depth)),
                Stands::Bound(outside) => {
                Stands::Value(value, there) => {
                steps,
                Tm::Let(..) | Tm::The(..) | Tm::Sys(_) | Tm::CofTop | Tm::CofBot | Tm::CofEq(..)
                Tm::Sys(rows) if k % 2 == 1 => Some(self.row(ts.arg(rows, k - 1), part, inner)),
                todo.pop();
                todo.pop();
                ts.with_level(l, |l| out.level(l));
                ts.with_lit(l, |lit| {
                values,
                }
                }
                }
                }
                });
                };
            (0, 0)
            (around, depth)
            (body, inner) = (rest, self.under(inner, Stands::Argument(x, around, rest)));
            ) || matches!(node, Tm::Def(d, _) if values.contains_key(&d));
            .all(|it| self.named.contains(it))
            .all(|k| self.writes(body, k))
            .extend_from_slice(&(b.len() as u64).to_le_bytes());
            .map(|k| self.row(ts.arg(rows, k - 1), ts.arg(rows, k), at));
            .then_some(())?;
            .then_some(digest)
            _ => (self.value_of(t)?, false),
            _ => 0,
            _ => self.message(&m),
            _ => self.source.node(t, &mut record),
            any |= matches!(
            arguments.push(x);
            for &(face, t) in &p.boundary {
            from = to;
            if let Some((_, row)) = ts.sys_parts(t).into_iter().find(again) {
            if self.known.contains_key(&t) {
            if self.loose(t) > index && seen.insert((t, index)) {
            if todo.len() == before {
            inner = match (node, self.over(t, k)) {
            known,
            known: Map::new(),
            let (f, a) = ts.field(fs, k);
            let again = |it: &(TmId, TmId)| self.term(it.0, at) == self.term(face, at);
            let before = todo.len();
            let boundary = matches!((node, k), (Tm::ExtBody(..), 1) | (Tm::SubTy(..), 2));
            let mut through = ThroughLets {
            let one = match node {
            let Tm::Lam(_, rest) = ts.get(body) else {
            m.count(p.boundary.len());
            m.str("antt def body");
            m.term(body);
            nodes += 1;
            out.count(kids.len());
            out.each(kids.iter().copied());
            out.run(ts, kids);
            out.u8(tag);
            out.u8(tag);
            Part::Bytes(b) => h.update(b),
            Part::Bytes(b) => h.update(b),
            Part::Term(_) => h.digest_in(&terms.next().expect("one for each").0),
            Part::Term(t) => h.digest_in(&known[&t].0),
            parts.push(one.unwrap_or_else(|| self.term(part, inner)));
            parts.sort();
            record.clear();
            return i.0 + 1;
            return known;
            return known;
            return None;
            return None;
            return record.digest_of(&[self.term(f, at), x]);
            return self.applied((t, body), inner, x);
            rows.len() as u32 - 1
            rows.push((around, it));
            rows.push(inner);
            self.source.node(t, &mut record);
            self.source.node(t, &mut record);
            self.str(&ts.name_str(f));
            self.term(a);
            self.term(root);
            Some(Ok(Some(all))) => m.digest_of(&all),
            source: Source { ts, names, rename },
            source: Source { ts, names, rename },
            t = f;
            take(Part::Bytes(&self.bytes[from..to]));
            take(Part::Term(t));
            Tm::App(..) | Tm::Def(..) if let Some(digest) = self.reduced(t, (around, depth)) => {
            Tm::App(f, u) => {
            Tm::App(f, x) if matches!(ts.get(f), Tm::Let(..)) => {
            Tm::Bind(_, b) => cubical(out, 31, &[b]),
            Tm::Box(kids) => cubical_run(out, 47, kids),
            Tm::Cap(kids) => cubical_run(out, 48, kids),
            Tm::CLam(_, b) => cubical(out, 33, &[b]),
            Tm::Coe(r, s, a, u) => cubical(out, 42, &[r, s, a, u]),
            Tm::CofAnd(p, q) => cubical(out, 25, &[p, q]),
            Tm::CofBot => cubical(out, 28, &[]),
            Tm::CofEq(r, s)
            Tm::CofEq(r, s) => cubical(out, 24, &[r, s]),
            Tm::CofEq(r, s) if self.term(r, (around, depth)) == self.term(s, (around, depth)) => {
            Tm::CofOr(p, q) => cubical(out, 26, &[p, q]),
            Tm::CofSym(d) => {
            Tm::CofTop => cubical(out, 27, &[]),
            Tm::CofType => cubical(out, 23, &[]),
            Tm::Con(c, args) => {
            Tm::DataTy(s, ls) => {
            Tm::Def(d, ls) => {
            Tm::Elim(s, ls) => {
            Tm::Ext(..) | Tm::ExtLam(..) => 1,
            Tm::Ext(_, b) => cubical(out, 35, &[b]),
            Tm::ExtApp(kids) => cubical_run(out, 37, kids),
            Tm::ExtBody(a, s) => cubical(out, 51, &[a, s]),
            Tm::ExtLam(_, b) => cubical(out, 36, &[b]),
            Tm::FCoe(r, s, a, u) => cubical(out, 49, &[r, s, a, u]),
            Tm::HCom(kids) => cubical_run(out, 43, kids),
            Tm::I0 => cubical(out, 21, &[]),
            Tm::I1 => cubical(out, 22, &[]),
            Tm::ILam(_, b) => cubical(out, 32, &[b]),
            Tm::InS(u) => cubical(out, 39, &[u]),
            Tm::IType => cubical(out, 20, &[]),
            Tm::Lam(..) | Tm::Bind(..) | Tm::ILam(..) | Tm::CLam(..) => 1,
            Tm::Lam(_, b) => {
            Tm::LamP(p, b) => cubical(out, 34, &[p, b]),
            Tm::Let(..) => u32::from(k == 2),
            Tm::Let(_, _, value, body) if self.put_in => {
            Tm::Let(_, a, d, u) => {
            Tm::Lit(l) => {
            Tm::Meta(m) => {
            Tm::OutS(u) => cubical(out, 40, &[u]),
            Tm::PathCon(c, ls) => {
            Tm::Pi(..) | Tm::LamP(..) => u32::from(k == 1),
            Tm::Pi(_, a, b) => {
            Tm::Prf => cubical(out, 30, &[]),
            Tm::PrfType(p) => cubical(out, 29, &[p]),
            Tm::Proj(u, f) => {
            Tm::Rec(fs) => {
            Tm::RecordTy(r, ls) => {
            Tm::RecTy(_) => k as u32,
            Tm::RecTy(fs) => {
            Tm::Spec(kids) => cubical_run(out, 54, kids),
            Tm::SubTy(a, p, u) => cubical(out, 38, &[a, p, u]),
            Tm::Sys(kids) => cubical_run(out, 41, kids),
            Tm::TCoe(kids) => cubical_run(out, 50, kids),
            Tm::The(_, body) => (body, true),
            Tm::The(_, it) => return self.term(it, (around, depth)),
            Tm::The(a, u) => {
            Tm::Type(l) => {
            Tm::V(r, a, b, e) => cubical(out, 44, &[r, a, b, e]),
            Tm::Var(i) => match self.stands(i.0, around) {
            Tm::Var(i) => {
            Tm::VIn(kids) => cubical_run(out, 45, kids),
            Tm::VProj(kids) => cubical_run(out, 46, kids),
            todo.extend(record.terms().filter(|k| !self.known.contains_key(k)));
            ts.with_level(ts.level_arg_id(ls, k), |l| self.level(l));
            Vec::from_iter(roots.iter().map(|&t| through.term(t, (0, 0))))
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
            },
            };
            };
            };
            };
        &mut self,
        (0..rows.len() as u32)
        (self.the_one_row(t, at)).unwrap_or_else(|| self.term(t, at))
        *self.numbers.entry((around, it)).or_insert_with(|| {
        // a cubical form: its tag, the number of its children, the children
        // children are; until then they are put after it.
        // No recursion: a term is as deep as its source nests. The last entry is hashed once all its
        antt_text::digest::encode_level(l, &mut |b| self.bytes.extend_from_slice(b));
        clippy::disallowed_fields,
        clippy::disallowed_fields,
        d: &Def,
        data(d, &mut m);
        def_body(d, &mut m);
        def_body(d, &mut m);
        def_interface(d, &mut m);
        def_interface(d, &mut m);
        DefBody::Assumed => m.str("antt def assumed"),
        DefBody::Checked(_) | DefBody::Assumed | DefBody::Withheld => "antt def iface",
        DefBody::Checked(body) => {
        DefBody::Sealed => "antt sealed iface",
        DefBody::Sealed => m.str("antt def sealed"),
        DefBody::Symbol(_) => "antt symbol iface",
        DefBody::Symbol(_) => m.str("antt def symbol"),
        DefBody::Withheld => unreachable!("{:?}: it unwinds", body.term()),
        digest
        each.all(|it| it == first).then_some(first)
        false
        for &(to, t) in &self.places {
        for (k, part) in record.terms().enumerate() {
        for k in 0..fs.len() {
        for k in 0..ls.len() {
        for root in m.terms() {
        for x in arguments.into_iter().rev() {
        if let Some(&known) = self.known.get(&(t, around, depth, self.put_in)) {
        if let Some(&known) = self.loose.get(&t) {
        if let Some(p) = &c.path {
        if let Tm::CofEq(..) = node {
        if let Tm::Sys(_) = ts.get(t) {
        if let Tm::Var(i) = self.source.ts.get(t) {
        if self.put_in {
        known: Map<TmId, TreeDigest>,
        let (around, depth) = if self.loose(t) == 0 {
        let (mut any, mut nodes) = (false, 1024);
        let (mut body, ascribed) = match ts.get(t) {
        let (mut h, mut terms) = (Sha256::new(), terms.iter());
        let (mut inner, mut rows) = (around, Vec::new());
        let (mut todo, mut seen) = (vec![(t, index)], Set::new());
        let (node, mut record, mut parts) = (ts.get(t), Parts::default(), Vec::new());
        let (ts, mut arguments) = (self.source.ts, Vec::new());
        let (ts, mut m) = (self.source.ts, Parts::default());
        let (ts, names) = (self.ts, self.names);
        let [ty, value] = [ty, value].map(|it| self.term(it, at));
        let all = |_: &mut _| termmap::visiting_at_most(stack, 64 * nodes, all);
        let all = |steps: &mut _| {
        let cubical = |out: &mut Parts, tag: u8, kids: &[TmId]| {
        let cubical_run = |out: &mut Parts, tag: u8, kids: Args| {
        let digest = record.digest_of(&parts);
        let digest = self.term(body, (inner, depth));
        let each = |(k, part)| self.loose(part).saturating_sub(self.over(t, k));
        let first = each.next()?;
        let holds = |k: &usize| !matches!(ts.get(ts.arg(rows, *k)), Tm::Sys(it) if it.is_empty());
        let inner = (self.under(at.0, Stands::Value(value, at.0)), at.1);
        let levels = Vec::from_iter((0..levels.len()).map(|k| ts.level_arg(levels, k)));
        let most = record.terms().enumerate().map(each).max().unwrap_or(0);
        let mut each = ((1..rows.len()).step_by(2).filter(holds))
        let mut from = 0;
        let mut h = Sha256::new();
        let mut inner = (around, depth);
        let mut m = Parts::default();
        let mut m = Parts::default();
        let mut m = Parts::default();
        let mut m = Parts::default();
        let mut record = Parts::default();
        let mut record = Parts::default();
        let mut record = Parts::default();
        let mut todo = vec![root];
        let roots = Vec::from_iter(m.terms());
        let row = (0..i).fold(around, |at, _| self.rows[at as usize].0);
        let rows = &mut self.rows;
        let Tm::Def(d, levels) = ts.get(t) else {
        let Tm::Let(_, ty, value, body) = self.source.ts.get(f) else {
        let Tm::Sys(rows) = ts.get(t) else {
        let ts = self.source.ts;
        let ts = self.source.ts;
        let ts = self.source.ts;
        let ts = self.source.ts;
        let value = *self.values.get(&d)?;
        m.digest(&self.known)
        m.each([c.ctor_ty, c.ctor_tm]);
        m.each([c.iota.lhs, c.iota.rhs]);
        m.each([s.formation_ty, s.elim_ty]);
        m.fields(self.source.ts, fs);
        m.str(&c.name);
        m.str(&s.name);
        m.term(bound);
        m.u32(c.dims);
        m.u32(c.sort);
        m.u32(s.nindices);
        match any.then(|| termmap::outside_a_task(stack, all)) {
        match node {
        match self.source.ts.get(t) {
        match ts.get(t) {
        most
        names: &'a dyn RefNames,
        reason = "it compares the kernel's items after the end of a check, never inside a group's elaboration"
        reason = "it compares the kernel's items after the end of a check, never inside a group's elaboration"
        record(self.source.ts, r, &mut m);
        record.digest_of(&[ty, value, self.applied((t, body), inner, x)])
        rename: &'a Renaming<'a>,
        rows.iter()
        rows.retain(|_| ascribed);
        self.bytes
        self.bytes.clear();
        self.bytes.extend_from_slice(&x.to_le_bytes());
        self.bytes.extend_from_slice(b);
        self.bytes.push(x);
        self.count(fs.len());
        self.count(ls.len());
        self.count(run.len());
        self.each((0..run.len()).map(|k| ts.arg(run, k)));
        self.in_order(|part| match part {
        self.in_order(|part| match part {
        self.known
        self.known.insert((t, around, depth, self.put_in), digest);
        self.known[&root]
        self.loose.insert(t, most);
        self.message(&m)
        self.message(&m)
        self.message(&m)
        self.message(&m)
        self.named.insert(row);
        self.places.clear();
        self.places.iter().map(|&(_, t)| t)
        self.places.push((self.bytes.len(), t));
        self.rows[row as usize].1
        self.source.node(f, &mut record);
        self.source.node(t, &mut record);
        self.steps.probe();
        self.steps.step();
        self.steps.step();
        self.steps.step();
        self.string(s.as_bytes());
        self.u32(u32::try_from(n).expect("fewer than 2³²: the kernel's runs are 32 bits wide"));
        Some(termmap::at_levels(ts, self.steps, value, &levels))
        stack: StackBudget,
        take(Part::Bytes(&self.bytes[from..]));
        terms.into_iter().for_each(|t| self.term(t));
        TreeDigest(h.finish())
        TreeDigest(h.finish())
        ts.for_each_reachable(&roots, |_, node| {
        ts: &'a Terms,
        values: &Map<DefId, TmId>,
        Walk {
        Walk {
        Walk::over(g.terms(), g, rename)
        while let Some(&t) = todo.last() {
        while let Some((t, index)) = todo.pop() {
        while let Tm::App(f, x) = ts.get(t) {
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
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
    #[expect(
    #[expect(
    ) -> TreeDigest {
    ) -> Walk<'a> {
    )]
    )]
    /// ([`Walk::into_known`]).
    /// (`antt_terms`'s `trace.rs`, `TermEncoder::visit`; `docs/export-format.md`, section 2). The match
    /// [`Self::definition`], but for what turns on whether antt found a term or read it: a `let`'s value counts as its variable, there with its own `let`s put in, an ascription as its term, a system
    /// [`Walk::new`] for any arena and any way of naming what its terms refer to.
    /// [`Walk::over`], going on from what an earlier walk over the same arena, names and renaming had worked out
    /// A byte string, its length first.
    /// A data declaration: all that its content hash (`antt_text::digest`) covers.
    /// A definition: its level arity, its type, and its body or that it has none. Not its name.
    /// A record declaration: all that its content hash covers.
    /// A record type's fields: how many, and each one's name and type.
    /// added to the kernel does not compile until it is written here.
    /// All that was written, in order.
    /// each term, in order, with how many of `bytes` come before it
    /// each with the one further out; the first stands for none
    /// has no wildcard and no `..`, and its `_` are binders' names: a form, or a field of a form, that is
    /// How many fields there are, then each one's name and its type or value.
    /// How many of something follow.
    /// How many terms the run holds, then the terms.
    /// how many variables are bound outside it, those of `let`s apart
    /// How many variables the node binds over its part of that number.
    /// It recurses, and a part under several `let`s is gone into under each; where that takes too long, all counts as it stands.
    /// Of a system whose rows are one term, but for those that are `[ ]`.
    /// Of a λ at no more arguments than it binds: an ascribed one that names them all, or a definition's value.
    /// Of the application `t`, with `f` for its function and the argument `x` put under the `let`s of `f`.
    /// Of the row `t` at `face`.
    /// one more than the greatest free index
    /// SHA-256 of the bytes, with each term's digest, which `known` holds, at its place.
    /// The digest of an item's message, its roots' digests at their places.
    /// the digest of every node met so far
    /// The digest of every node met so far, for [`Walk::resumed`].
    /// The digest of the term at `root`.
    /// The record of the node `t` as the kernel's encoder writes it, tags and all, but for the renaming
    /// the rows that a variable has named
    /// The same with these digests, in order.
    /// The terms alone, in order.
    /// the walk is in a value that stands for its variable
    /// What the definition `t` counts as, at its levels.
    /// Whether the variable of that index stands in `t`.
    /// whose rows, but for `[ ]`, are one term as that term (not a boundary), a system in a row as its own row at that face, `r = r` as `⊤`, `0 = 1` as `⊥`, `r = s` as `s = r`, `(let x = a in f) b` as `let x = a in f b`, an ascribed λ at arguments that it names as its body with these put in, and a definition among `values` as its value.
    /// with the body of its λ
    Argument(TmId, Around, TmId),
    Bound(u32),
    Bytes(&'r [u8]),
    bytes: Vec<u8>,
    clippy::disallowed_fields,
    clippy::disallowed_methods,
    Cow::Borrowed(name)
    fn applied(&mut self, (t, f): (TmId, TmId), at: (Around, u32), x: TreeDigest) -> TreeDigest {
    fn clear(&mut self) {
    fn count(&mut self, n: usize) {
    fn digest(&self, known: &Map<TmId, TreeDigest>) -> TreeDigest {
    fn digest_of(&self, terms: &[TreeDigest]) -> TreeDigest {
    fn each(&mut self, terms: impl IntoIterator<Item = TmId>) {
    fn fields(&mut self, ts: &Terms, fs: Fields) {
    fn in_order(&self, mut take: impl FnMut(Part<'_>)) {
    fn level(&mut self, l: &Level) {
    fn levels(&mut self, ts: &Terms, ls: LevelArgs) {
    fn loose(&mut self, t: TmId) -> u32 {
    fn message(&mut self, m: &Parts) -> TreeDigest {
    fn node(&self, t: TmId, out: &mut Parts) {
    fn over(&self, t: TmId, k: usize) -> u32 {
    fn reduced(&mut self, mut t: TmId, (around, depth): (Around, u32)) -> Option<TreeDigest> {
    fn row(&mut self, face: TmId, t: TmId, at: (Around, u32)) -> TreeDigest {
    fn run(&mut self, ts: &Terms, run: Args) {
    fn stands(&mut self, i: u32, around: Around) -> Stands {
    fn str(&mut self, s: &str) {
    fn string(&mut self, b: &[u8]) {
    fn term(&mut self, t: TmId) {
    fn term(&mut self, t: TmId, (around, depth): (Around, u32)) -> TreeDigest {
    fn terms(&self) -> impl Iterator<Item = TmId> + '_ {
    fn the_one_row(&mut self, t: TmId, at: (Around, u32)) -> Option<TreeDigest> {
    fn u32(&mut self, x: u32) {
    fn u8(&mut self, x: u8) {
    fn under(&mut self, around: Around, it: Stands) -> Around {
    fn value_of(&mut self, t: TmId) -> Option<TmId> {
    fn writes(&mut self, t: TmId, index: u32) -> bool {
    for c in &d.cons {
    for s in &d.sorts {
    if let DefBody::Symbol(bound) = body {
    known: Map<(TmId, Around, u32, bool), TreeDigest>,
    known: Map<TmId, TreeDigest>,
    let body = d.body;
    let body = d.body;
    loose: Map<TmId, u32>,
    m.count(d.cons.len());
    m.count(d.sorts.len());
    m.fields(ts, r.fields);
    m.fields(ts, r.params);
    m.level(&d.level);
    m.level(&r.level);
    m.str("antt data decl");
    m.str("antt record decl");
    m.str(&r.name);
    m.str(match body {
    m.term(d.ty);
    m.term(r.formation_ty);
    m.u32(d.level_params);
    m.u32(d.level_params);
    m.u32(r.level_params);
    match body {
    named: Set<Around>,
    names: &'a dyn RefNames,
    numbers: Map<(Around, Stands), Around>,
    places: Vec<(usize, TmId)>,
    pub fn data(&mut self, d: &DataDecl) -> TreeDigest {
    pub fn definition(&mut self, d: &Def) -> TreeDigest {
    pub fn definition_as_meant(
    pub fn fields(&mut self, fs: Fields) -> TreeDigest {
    pub fn into_known(self) -> Map<TmId, TreeDigest> {
    pub fn new(g: &'a Globals, rename: &'a Renaming<'a>) -> Walk<'a> {
    pub fn over(ts: &'a Terms, names: &'a dyn RefNames, rename: &'a Renaming<'a>) -> Walk<'a> {
    pub fn record(&mut self, r: &RecordDecl) -> TreeDigest {
    pub fn resumed(
    pub fn term(&mut self, root: TmId) -> TreeDigest {
    put_in: bool,
    reason = "a test reads what it likes"
    rename: &'a Renaming<'a>,
    rows: Vec<(Around, Stands)>,
    source: Source<'a>,
    source: Source<'a>,
    steps: &'s mut termmap::Bounded,
    Term(TmId),
    ts: &'a Terms,
    Value(TmId, Around),
    values: &'s Map<DefId, TmId>,
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
#[allow(
#[cfg(test)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[derive(Default)]
)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//!
//!
//!
//! A [`TreeDigest`] is SHA-256 of a node's record in that module's encoding (a tag for its form, its
//! A record that left something out would make two different items read the same. So each record and
//! each item's message has one writer here, and `tree/tests.rs` reads what the same writers write as
//! indices, field names, levels and literals, the NAMES of the items it refers to, no binder's name)
//! No recursion and no budget, but in [`Walk::definition_as_meant`]: time and memory are linear in nodes that the session already holds.
//! own for each root. Here each node has a digest, worked out once for all the terms that hold it.
//! Printed text can say too, but is exponentially long where a term shares much.
//! sessions they stand. A name says nothing of what the item named is: compare that item too.
//! terms have one digest exactly if they are the same tree up to binders' names, in whichever
//! that module's streams, back-references and all, and holds that to its digests.
//! The items' content hashes say it of whole items (`antt_text::digest::hash_term`), by a walk of their
//! Whether two kernel items are the same tree, however each shares its subterms.
//! with each child's digest where that module writes the child's stream. Short of a collision, two
///
/// `path` exactly if its number of dimensions, which is written, is not 0.
/// A stretch of the bytes, or the term that stands between two.
/// business: the term's digest here, its stream in the kernel.
/// constructors, records and fields are read under their own.) For the auxiliaries that the
/// Digests of terms in which the variable of a `let` is its value.
/// elaborator numbers by metavariable (`f.@12`), whose numbers any edit moves.
/// fixed width, little-endian; what varies in length has its length before it.
/// It must send no two definitions of a session to one name, or references to the two read alike.
/// places of terms, a node's children or an item's roots. What stands at such a place is the reader's
/// The [`Renaming`] that leaves every name as it is.
/// The digest of a term, or of an item, as a tree (see the module). Not one of the hashes of `antt_text::digest`,
/// The message under a data declaration's content hash. Nothing marks whether a constructor's faces follow: it has a
/// The message under a definition's body hash.
/// The message under a definition's interface hash. (This and the three below: `docs/export-format.md`, section 3.)
/// The message under a record declaration's content hash.
/// The name under which a reference to a DEFINITION is read, given its kernel name. (Sorts,
/// The primitives are antt-text's (`antt_text::hash::Sha256`; `docs/export-format.md`, section 1):
/// The tree digests of one session's terms under one renaming, each node's worked out once.
/// What is written for one node (its record) or for one item (its message): bytes, and among them the
/// What the variables around a term stand for: the number of the innermost one's row.
/// Where terms are read from.
/// which are of other bytes: the type keeps the two apart.
enum Part<'r> {
enum Stands {
fn data(d: &DataDecl, m: &mut Parts) {
fn def_body(d: &Def, m: &mut Parts) {
fn def_interface(d: &Def, m: &mut Parts) {
fn record(ts: &Terms, r: &RecordDecl, m: &mut Parts) {
impl Parts {
impl Source<'_> {
impl ThroughLets<'_, '_> {
impl<'a> Walk<'a> {
mod tests;
pub fn unrenamed(name: &str) -> Cow<'_, str> {
pub struct TreeDigest(Digest);
pub struct Walk<'a> {
pub type Renaming<'a> = dyn for<'n> Fn(&'n str) -> Cow<'n, str> + 'a;
struct Parts {
struct Source<'a> {
struct ThroughLets<'a, 's> {
type Around = u32;
use antt_terms::data::{DataDecl, Face};
use antt_terms::globals::{Def, DefBody};
use antt_terms::level::Level;
use antt_terms::record::RecordDecl;
use antt_terms::syntax::{Args, DefId, Fields, LevelArgs, Terms, Tm, TmId};
use antt_terms::{Globals, StackBudget};
use antt_text::digest::RefNames;
use antt_text::hash::{Digest, Sha256};
use crate::elab::termmap::{self, Steps as _};
use crate::hash::{Map, Set};
use std::borrow::Cow;
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
