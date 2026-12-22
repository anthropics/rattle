















































                            .name(&[&self.g.terms.bytes(name), "ᴰ".as_bytes()].concat()),
                        doms: nd,
                        hypothesis: (0..nd).fold(body, |t, _| self.b.lam(y, Binder::Term, t)),
                        indices: self.all_moved(indices, &under).into(),
                        self.b
                        sort: *sort,
                    && k < length
                    (body, k) = (inner, k + 1);
                    );
                    ..
                    // under its own face the filler is the tube
                    at.depth += 1;
                    at.of.push(np + k);
                    beside.of.push(np + ns + k);
                    dependent.push(parts.any(|(&t, d)| terms.mentions(t, d, d + earlier)));
                    dependent.push(terms.mentions(t, 0, earlier));
                    doms,
                    doms.push(self.named(own, &ys, end));
                    doms: ys,
                    indices,
                    indices,
                    let (_, body) = self.over(doms, indices, &beside, np + sort, np + ns + k);
                    let (under, y) = (at.deeper(nf - k).bound(nd), self.b.name(b"y"));
                    let (ys, end) = self.over(ys, indices, &at, np + sort, at.depth - 1);
                    let along = self.motive_at(ty, &at.deeper(2), itself);
                    let end = self.d.moved(to, &at.deeper(1));
                    let inner = self.read(body, &at.bound(1), 0);
                    let itself = self.d.moved(body, &at.deeper(1).bound(1));
                    let moved = self.d.b.mk(Node::Coe([z, end, along, inner]));
                    let mut parts = (doms.iter().zip(0..)).chain(indices.iter().map(|e| (e, nd)));
                    let nd = doms.len() as u32;
                    names.push(
                    names: own,
                    out.push([self.d.moved(psi, at), moved]);
                    recs.push(None);
                    recs.push(Some(RecInfo {
                    sort,
                    sort,
                    }));
                &[self.b.name(b"x")],
                &Field::Ext(t) => {
                &self.data.sorts[sort as usize].names[..],
                doms,
                Field::Ext(_) => at.of.push(at.depth - 1),
                Field::Rec {
                Field::Rec {
                for &[psi, body] in tubes {
                indices,
                let (doms, inner) = self.tele(doms, at);
                let (far, z) = (self.d.b.var(n), self.d.b.var(0));
                let (fields, dims) = args[np as usize..].split_at(c.fields as usize);
                let (method, dims) = (self.method_at(c.at, fields, at), self.d.all_moved(dims, at));
                let (mut body, mut k) = (m, 0);
                let (r, s) = (self.d.moved(from, at), self.d.moved(to, at));
                let (r, s) = (self.d.moved(from, at), self.d.moved(to, at));
                let (whole, z) = (self.d.moved_with(filler, at, Some(s)), self.d.b.var(0));
                let args = self.d.all_moved(&args, at);
                let body = self.read(body, &at.bound(k as u32), length - k);
                let c = self.d.g.con(c);
                let cap = self.d.b.mk(Node::Coe([r, s, line, cap]));
                let cap = self.read(cap, at, 0);
                let end = self.sort_at(*sort, inner.depth, &indices);
                let far = self.d.b.var(n);
                let filled = self.d.moved_with(filler, &at.deeper(1), Some(z));
                let filler = self.d.b.mk(Node::FCoe([from, far, line, inner]));
                let filler = self.d.b.mk(Node::HCom([from, far, ty, cap], tubes));
                let hypothesis = self.d.var(at.depth, at.position(n - 1 - ix) + 1);
                let indices = self.all_moved(indices, &inner);
                let inner = self.read(inner, at, 0);
                let landing = self.motive_at(ty, at, whole);
                let line = self.d.moved_with(filler, &at.deeper(1), Some(z));
                let line = self.motive_at(ty, &at.deeper(1), line);
                let motive = self.motive_at(line, &at.bound(1), filled);
                let mut out = Vec::new();
                names,
                out.push(self.read(a, at, doms.len()));
                self.d.b.app(hypothesis, &args)
                self.d.b.lams(k as u32, body)
                self.d.b.mk(Node::Coe([r, s, motive, inner]))
                self.d.b.mk(Node::ExtApp(method, &dims))
                self.d.b.mk(Node::HCom([r, s, landing, cap], &out))
                self.named(names, &doms, end)
                sort,
                while let Node::Lam(_, inner) = terms.node(body)
                {
                }
                }
                }
                }
                }
                } => {
                } => {
            && let Some(copy) = self.copied(t, 0, at, &mut (n as usize / 4))
            && n <= at.len()
            &Field::Ext(t) => self.moved(t, at),
            ..self.clone()
            .concat();
            .map_or(k, |j| self.of[j as usize])
            // coe in the motive along the coercion's own filler
            // com in the motive along the composite's own filler
            ]
            _ => self.b.mk(Node::Moved(t, &env)),
            _ => unreachable!("a boundary"),
            _ if !used(ix) => self.b.mk(Node::Nat(0)),
            all.of.push(at.depth);
            at.depth += 1;
            at.depth += 1;
            at.depth += 1;
            at.of.push(at.depth);
            b,
            closed: !indexed && np == 0,
            cons: cons.into(),
            data,
            data.derived.get_or_init(|| info);
            dependent: dependent.into(),
            depth,
            doms.push(self.field_type(field, &at));
            end = self.b.named(Node::Ext(con.dims, end, &faces), dims);
            Field::Rec {
            fields.push(self.field_type(field, &at));
            fields: fields.into(),
            g,
            if let Field::Rec { doms, .. } = field {
            info.shared.get_or_init(|| made);
            let (d, read) = (&mut *self, Map::default());
            let at = at.deeper(con.dims);
            let dims = &con.names[con.fields.len()..];
            let dims = vec![self.b.mk(Node::Interval); con.dims as usize];
            let doms = self.family(sort, self.np() + sort);
            let earlier = at.len() - np;
            let elim_ty = OnceLock::new();
            let end = self.sort_at(con.sort, at.depth, &indices);
            let face = |&[xi, m]: &[Tm; 2]| [xi, reader.read(m, &whole, 0)];
            let faces = Vec::from_iter(con.boundary.iter().map(face));
            let family = over(&mut self.b, &sort.names, &sort.indices, universe);
            let former_ty = over(&mut b, &record.names, &record.params, universe);
            let former_ty = over(&mut self.b, &data.names, &data.params, family);
            let indices = self.all_moved(&con.indices, &at);
            let info = Deriver::new(g, pen, meter, DataId(item.0)).derive();
            let made = Deriver::new(self.g, &mut self.lasting, meter, d).shared();
            let meter = &mut self.meter.for_all(None);
            let mut b = g.terms.build(pen);
            let mut reader = Reader { d, read };
            let names = [
            let ty = over(&mut self.b, &con.names, &[&fields[..], &dims].concat(), end);
            let ty = over(&mut self.b, &self.data.names, &self.data.params, ty);
            let universe = b.mk(Node::Type(record.universe));
            levels,
            match field {
            match field {
            meter,
            named: named_later(terms, &fields, &target).into(),
            names.push(name);
            Node::Con(c, fields) => self.method_at(self.d.g.con(c).at, fields, at),
            Node::FCoe([from, to, line, inner]) => {
            Node::HCom([from, to, ty, cap], tubes) => {
            Node::Lam(..) => {
            Node::PathCon(c, _) => {
            Node::Var(_) => env[0],
            Node::Var(ix) => {
            None => outer.expect("a variable of the text"),
            out.push(self.d.moved(a, at));
            out.push(self.moved(t, &at));
            own,
            path,
            PathInfo { ty, target: end }
            plain: !indexed && data.cons.iter().all(|c| c.dims == 0),
            record.derived.get_or_init(|| RecordInfo { former_ty });
            recs: recs.into(),
            return copy;
            return known;
            return known;
            return self.b.mk(Node::Con(id, &own));
            return Some(self.var(at.depth + d, at.position(at.len() - 1 - (ix - d))));
            return Some(t);
            return t;
            return t;
            return true;
            self.meter.tick(np.into());
            self.meter.tick(np.into());
            self.var(depth, self.np() + sort),
            self.var(inner.depth, x),
            self.vars(depth, first..depth),
            self.vars(inner.depth, at.depth..inner.depth),
            shared.push(self.method(con, c));
            shared.push(self.named(&names, &doms, kappa));
            shared: OnceLock::new(),
            Some(k) => self.var(at.depth, at.position(k)),
            sorts.push(SortInfo { former_ty, elim_ty });
            sorts: sorts.into(),
            target: target.into(),
            unreachable!("a sort")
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
        (doms, self.b.app(h, &args))
        (names.iter().zip(doms).rev()).fold(end, |cod, (&x, &dom)| self.b.pi(x, dom, cod))
        (out, at)
        );
        );
        *cell.get_or_init(|| made)
        *fuel = fuel.checked_sub(terms.kids(t).count())?;
        // No task is charged for what the first one makes, and none waits for another with a builder in hand.
        // the parameters and the external fields so far: among the earlier fields, and among eliminators and all fields
        all
        all.depth = at.depth;
        args.push(built);
        args.push(self.b.app(x, &ys));
        args.push(x);
        b.pi(if named { x } else { Name(0) }, dom, cod)
        ConInfo {
        DataInfo {
        Decl::Data(data) => {
        Decl::Def(_) | Decl::Symbol(_) => unreachable!(),
        Decl::Record(record) => {
        Deriver {
        doms
        doms.push(self.sort_at(sort, at.depth, &indices));
        for &t in tele {
        for (&a, field) in args.iter().zip(&self.d.data.cons[c as usize].fields) {
        for (con, c) in self.data.cons.iter().zip(0..) {
        for (field, &name) in con.fields.iter().zip(&con.names) {
        for (field, k) in con.fields.iter().zip(0..) {
        for sort in &data.sorts {
        for sort in 0..self.ns() {
        if (0..n).all(|ix| !used(ix) || stays(ix)) {
        if at.depth == at.len() && n <= at.depth {
        if con.dims == 0 {
        if con.dims > 0 {
        if info.shared.get().is_none() {
        if let Node::Var(ix) = terms.node(t) {
        if let Some(&known) = cell.get() {
        if let Some(&known) = self.read.get(&key) {
        if n > 64
        if terms.loose(t) <= d {
        if test(terms.node(t)) {
        it
        it.of.extend(self.depth..it.depth);
        k.checked_sub(self.params)
        let ((head, args), np) = (spine(&self.d.g.terms, ty), self.d.np());
        let (data, np) = (self.data, self.np());
        let (doms, inner) = self.tele(doms, at);
        let (head, args) = spine(terms, m);
        let (id, own) = (ConId(self.data.first_con.0 + c), self.vars(depth, at));
        let (motive, args) = (
        let (mut all, mut names) = (at.clone(), Vec::new());
        let (mut at, mut beside) = (Place::new(np, np), Place::new(np + ns + nf, np));
        let (mut b, data) = (g.terms.build(pen), g.data(own));
        let (mut doms, at) = self.tele(indices, &Place::new(depth, self.np()));
        let (mut doms, mut at) = (Vec::new(), Place::new(np + ns + c, np));
        let (mut fields, mut recs, mut dependent) = (Vec::new(), Vec::new(), Vec::new());
        let (mut out, mut at) = (Vec::new(), at.clone());
        let (np, ns) = (self.np(), self.ns());
        let (own, b) = (&self.data.sorts[sort as usize].names, &mut self.b);
        let (params, rest) = shared.split_at(self.data.params.len());
        let (shared, meter) = (info.shared.wait(), &mut self.meter.for_all(None));
        let (terms, np, n) = (&self.d.g.terms, self.d.np(), at.len());
        let (terms, np, ns, nf) = (&self.g.terms, self.np(), self.ns(), con.fields.len() as u32);
        let (x, ys) = (
        let all = Vec::from_iter(positions.into_iter().map(|p| self.var(depth, p)));
        let args = [&self.vars(depth, 0..self.np())[..], indices].concat();
        let built = self.built(con, c, inner, whole.of.clone());
        let cell = &info.sorts[sort as usize].elim_ty;
        let cons = Vec::from_iter(data.cons.iter().map(|con| self.con(con)));
        let constant = self.b.mk(Node::PathCon(id, self.levels));
        let depth = first + doms.len() as u32;
        let depth = self.depth + n;
        let doms = self.family(sort, first);
        let end = b.pis(rest, end);
        let end = over(b, &[&own[..], &[x]].concat(), &doms, end);
        let end = self.b.app(motive, &args);
        let entry = |ix: u32| match at.len().checked_sub(ix + 1) {
        let env = Vec::from_iter((0..n).rev().map(entry));
        let first = shared.len() as u32;
        let former = Node::Data(self.own, sort, self.levels);
        let former = self.b.mk(former);
        let h = self.var(inner.depth, h);
        let indexed = data.sorts.iter().any(|s| !s.indices.is_empty());
        let indices = &self.data.sorts[sort as usize].indices;
        let indices = self.vars(at.depth, depth..at.depth);
        let info = self.data(d).info();
        let inner = whole.depth;
        let kappa = self.b.level_param(self.data.levels);
        let kappa = self.b.mk(Node::Type(kappa));
        let key = (m, at.len(), length);
        let kids = kids.collect::<Option<Vec<_>>>()?;
        let kids = terms.kids(t).map(|(c, k)| self.copied(c, d + k, at, fuel));
        let levels = b.identity(data.levels);
        let made = Deriver::new(self.g, &mut self.lasting, meter, d).elim_type(shared, sort);
        let method = self.d.var(at.depth, self.d.np() + self.d.ns() + c);
        let motive = self.d.var(at.depth, np + sort);
        let motive = self.var(inner, np + con.sort);
        let mut args = self.all_moved(&con.indices, &at.deeper(con.dims));
        let mut args = self.all_moved(indices, &inner);
        let mut args = self.d.all_moved(&args[np as usize..], at);
        let mut end = self.b.app(motive, &args);
        let mut it = self.deeper(n);
        let mut out = Vec::new();
        let mut shared = self.data.params.to_vec();
        let mut sorts = Vec::new();
        let n = self.g.terms.loose(t);
        let named = variables_in(&self.g.terms, t);
        let Node::Data(_, sort, _) = self.d.g.terms.node(head) else {
        let of = Vec::new();
        let out = self.read_anew(m, at, length);
        let params = self.vars(depth, 0..self.np());
        let path = (con.dims > 0).then(|| {
        let stays = |ix: u32| ix < at.len() && at.depth - at.position(at.len() - 1 - ix) == ix + 1;
        let target = self.all_moved(&con.indices, &at);
        let terms = &self.g.terms;
        let universe = self.b.mk(Node::Type(data.universe));
        let used = |ix: u32| named.has(ix as usize);
        let whole = all.bound(con.dims);
        let x = b.name(b"x");
        match field {
        match self.g.terms.node(t) {
        match terms.node(head) {
        out
        over(b, &self.data.names, params, end)
        Place {
        Place { depth, params, of }
        runs.push(args);
        self.b.app(constant, &[params, own].concat())
        self.b.app(former, &args)
        self.b.var(depth - 1 - position)
        self.d.b.app(method, &out)
        self.d.b.app(motive, &args)
        self.d.meter.probe();
        self.data.params.len() as u32
        self.data.sorts.len() as u32
        self.meter.probe();
        self.meter.tick(all.len() as u64);
        self.meter.tick(at.of.len() as u64 / 16);
        self.meter.tick(first.into());
        self.meter.tick(kids.len() as u64);
        self.meter.tick(n.into());
        self.moved_with(t, at, None)
        self.named(&names, &doms, end)
        self.params + self.of.len() as u32
        self.read.insert(key, out);
        shared.into()
        Some(self.b.remake(t, &kids))
        t = f;
        ts.iter().map(|&t| self.moved(t, at)).collect()
        work.extend(terms.kids(t).map(|k| k.0).filter(|&k| seen.insert(k)));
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
        });
        };
        };
    (names.iter().zip(doms).zip(named).rev()).fold(end, |cod, ((&x, &dom), named)| {
    (t, runs.concat())
    /// A telescope at its new place, and the place under it.
    /// closed
    /// Constructor number c at the fields and dimensions that stand at these positions.
    /// its end, under the parameters, the fields and the dimensions
    /// no dimension and no index: composition goes through constructors
    /// no parameter and no index: coercion is the identity
    /// Of a sort of the declaration at the parameters and at indices ē: P ē x.
    /// the declaration's level parameters
    /// The domains ȳ of a recursive field x, and `h ē (x ȳ)` under them; h and x are given by position.
    /// The indices of a sort and an element of it, as a telescope under `depth` variables.
    /// The method of an earlier constructor at these fields, each recursive one followed by its reading.
    /// The reading of a boundary term that still takes `length` arguments.
    /// The same by writing it anew under `d` binders of its own, unless that takes more than `fuel` nodes.
    /// The sort at the parameters and these indices.
    /// The text at its new place. `outer` stands for one more variable, outside those that the place knows.
    /// The type of the method of constructor number c, under the parameters, the motives and the earlier methods.
    /// the types of the parameters, motives and methods, which all eliminators take first
    /// The variable at a position, counted from outside.
    /// Under more binders of both contexts.
    /// Under more binders of the new context alone.
    /// under the parameters and all earlier fields
    /// under the parameters and the fields
    /// under the parameters, all fields and the domains
    /// whether a later field's type or the target names the field
    /// whether the field's type names an earlier field
    /// λ ȳ. E ē (x ȳ), under the parameters, each sort's eliminator at its shared arguments, and all fields
    assert_eq!(names.len(), doms.len());
    b: Builder<'a>,
    crate::check::named_later(tele, after, |t| variables_in(terms, t))
    d: &'r mut Deriver<'a>,
    data: &'a Data,
    depth: u32,
    elim_ty: OnceLock<Tm>,
    false
    fn all_moved(&mut self, ts: &[Tm], at: &Place) -> Vec<Tm> {
    fn bound(&self, n: u32) -> Place {
    fn built(&mut self, con: &Con, c: u32, depth: u32, at: impl IntoIterator<Item = u32>) -> Tm {
    fn con(&mut self, con: &Con) -> ConInfo {
    fn copied(&mut self, t: Tm, d: u32, at: &Place, fuel: &mut usize) -> Option<Tm> {
    fn deeper(&self, n: u32) -> Place {
    fn derive(mut self) -> DataInfo {
    fn elim_type(&mut self, shared: &[Tm], sort: u32) -> Tm {
    fn family(&mut self, sort: u32, depth: u32) -> Vec<Tm> {
    fn field_type(&mut self, field: &Field, at: &Place) -> Tm {
    fn len(&self) -> u32 {
    fn method(&mut self, con: &Con, c: u32) -> Tm {
    fn method_at(&mut self, c: u32, args: &[Tm], at: &Place) -> Tm {
    fn motive_at(&mut self, ty: Tm, at: &Place, x: Tm) -> Tm {
    fn moved(&mut self, t: Tm, at: &Place) -> Tm {
    fn moved_with(&mut self, t: Tm, at: &Place, outer: Option<Tm>) -> Tm {
    fn named(&mut self, names: &[Name], doms: &[Tm], end: Tm) -> Tm {
    fn new(depth: u32, params: u32) -> Place {
    fn new(g: &'a Globals, pen: &'a mut Pen, meter: &'a mut Meter, own: DataId) -> Deriver<'a> {
    fn np(&self) -> u32 {
    fn ns(&self) -> u32 {
    fn over(&mut self, doms: &[Tm], indices: &[Tm], at: &Place, h: u32, x: u32) -> (Vec<Tm>, Tm) {
    fn position(&self, k: u32) -> u32 {
    fn read(&mut self, m: Tm, at: &Place, length: usize) -> Tm {
    fn read_anew(&mut self, m: Tm, at: &Place, length: usize) -> Tm {
    fn shared(&mut self) -> Tele {
    fn sort_at(&mut self, sort: u32, depth: u32, indices: &[Tm]) -> Tm {
    fn tele(&mut self, tele: &[Tm], at: &Place) -> (Vec<Tm>, Place) {
    fn var(&mut self, depth: u32, position: u32) -> Tm {
    fn vars(&mut self, depth: u32, positions: impl IntoIterator<Item = u32>) -> Vec<Tm> {
    g: &'a Globals,
    let all = || terms.all_free(t).iter().map(|&x| x as usize).collect();
    let mut runs = Vec::new();
    let mut work = Vec::from_iter(seen.insert(t).then_some(t));
    let named = named_later(b.terms, doms, &[end]);
    levels: Levels,
    match &g.item(item.0).decl {
    meter: &'a mut Meter,
    mut test: impl FnMut(Node) -> bool,
    of: Vec<u32>,
    own: DataId,
    params: u32,
    pub closed: bool,
    pub cons: Box<[ConInfo]>,
    pub dependent: Box<[bool]>,
    pub doms: u32,
    pub fields: Tele,
    pub fn elim_type(&mut self, d: DataId, sort: u32) -> Tm {
    pub former_ty: Tm,
    pub former_ty: Tm,
    pub hypothesis: Tm,
    pub indices: Tele,
    pub named: Box<[bool]>,
    pub path: Option<PathInfo>,
    pub plain: bool,
    pub recs: Box<[Option<RecInfo>]>,
    pub sort: u32,
    pub sorts: Box<[SortInfo]>,
    pub target: Tele,
    pub target: Tm,
    pub ty: Tm,
    read: Map<(Tm, u32, usize), Tm>,
    runs.reverse();
    seen: &mut Set<Tm>,
    shared: OnceLock<Tele>,
    t: Tm,
    terms.exact_mask(t).map_or_else(all, BitSet::word)
    terms: &Terms,
    while let Node::App(f, args) = terms.node(t) {
    while let Some(t) = work.pop() {
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
#[derive(Clone)]
) -> bool {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What is derived from a data declaration whose shape the kernel has admitted (theory-data.md, 17 to 19).
/// As soon as the declaration is in the table.
/// Closed types. The eliminator's has one more level parameter, and is made when it is asked for.
/// Of a constructor with dimensions.
/// The dependent reading of a constructor's boundary (19.2).
/// the outermost first. The parameters stay where they are.
/// Where a text is put: the length of the new context, and the position there of each variable of the old one,
/// Whether some node of the term that has not been `seen` satisfies the test.
/// Π over a telescope. A variable that nothing names has no name, as in an arrow that is written.
fn named_later(terms: &Terms, tele: &[Tm], after: &[Tm]) -> Vec<bool> {
fn over(b: &mut Builder, names: &[Name], doms: &[Tm], end: Tm) -> Tm {
fn variables_in(terms: &Terms, t: Tm) -> BitSet {
impl Machine<'_> {
impl Place {
impl Reader<'_, '_> {
impl<'a> Deriver<'a> {
pub fn any_node(
pub fn spine(terms: &Terms, mut t: Tm) -> (Tm, Vec<Tm>) {
pub struct ConInfo {
pub struct DataInfo {
pub struct PathInfo {
pub struct RecInfo {
pub struct RecordInfo {
pub struct SortInfo {
pub(super) fn install(g: &Globals, pen: &mut Pen, meter: &mut Meter, item: ItemId) {
struct Deriver<'a> {
struct Place {
struct Reader<'r, 'a> {
use crate::bitset::BitSet;
use crate::globals::{Con, ConId, Data, DataId, Decl, Field, Globals, ItemId, Tele};
use crate::hash::{Map, Set};
use crate::limit::Meter;
use crate::machine::Machine;
use crate::term::{Binder, Builder, Levels, Name, Node, Pen, Terms, Tm};
use std::sync::OnceLock;
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
