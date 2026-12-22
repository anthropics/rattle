










































                        let level = self.bound(self.var_at(binders, k)).level;
                        old.push(Self::place(level, depth + k, out));
                        || self.el.m.extends(self.cx.k, shared),
                    "a term is used outside the context in which it was written"
                    "audit: a text names another binder than is written for it"
                    && let Ok(tm) = self.el.m.unaudited(|m| m.read(&Ren::own(k), v))
                    (Node::Def(d, _), Some(prim)) if d == prim.j => m.elim_node(prim.id, 0, ls),
                    .el
                    .expect("a binder in scope");
                    .level(self.bound(self.var_at(pairs, 1)).level)
                    .m
                    .moved_by(body, [args.len() as u32, depth, 0], &put);
                    // (an open blank may stand at what has left, and does not read it)
                    _ => m.at_levels(t, ls),
                    a == b,
                    done.push(self.write(self.nth(parts, k), depth + k, out));
                    if k < binders.1 - binders.0 {
                    it.1 < from && el.m.terms.mentions(tm, from - 1 - it.1, from - it.1)
                    j.el.m.out().named(ext, names)
                    j.write(rest, depth, out)
                    let (family, faces) = (j.write(family, depth, out), j.all(faces, depth, out));
                    let ext = Node::Ext(dims.1 - dims.0, family, faces.as_chunks().0);
                    let names = j.el.m.terms.labels(names);
                    let tm = self.el.m.read(&Ren::own(k), v).ok()?;
                    let written = &mut self.el.matches.store.written;
                    out.extra.get(level)
                    return known;
                    return self.write(body, depth, out);
                    self.el.m.is_made_from(self.cx.k, shared)
                    self.el.matches.store.values.insert(t.0, v);
                    self.names_its_binders(At { tm, cx });
                    self.names_its_binders(At { tm, cx: k });
                    self.relocated(tm, k.depth, out)
                    Some(body)
                    Some(level)
                    Vec::from_iter((0..args.1 - args.0).map(|k| self.value_of(self.nth(args, k))));
                    written.entry(t.0).or_insert(At { tm, cx });
                    }
                (open && el.functions_around(self.cx).iter().any(calls)).then(|| el.a_gap_for(tm))
                (out.env, out.lets, out.home) = (k.env.list, k.lets, k);
                );
                );
                .broken::<()>("a term of the compiled match names a variable that is not in scope");
                .el
                .expect("a derived definition has its body");
                .iter()
                .map(|&x| self.bound(x));
                .matches
                .placed
                .rev()
                .store
                _ => None,
                _ => return None,
                assert!(
                assert!(
                at.expect("a variable of the term was given no value")
                cx: self.cx.k,
                E::App(f, _) => f,
                E::App(f, args) if matches!(self.read(f), E::At(..)) => break args,
                E::Lam(.., inner) | E::Let(.., inner) => inner,
                E::Lam(x, _, body) | E::ExtLam(x, _, body) if binder.is_none_or(|it| it == x) => {
                false => self.trivial_method(head.sort.0, k),
                for k in 0..parts.1 - parts.0 {
                if cfg!(antt_audit_read_back)
                if cfg!(antt_audit_read_back) {
                if cx.depth == self.cx.depth() {
                if keeps {
                if let Some(&known) = self.el.matches.store.values.get(&t.0).filter(|_| keeps) {
                if pairs.0 == pairs.1 {
                let (dom, cod) = (self.write(dom, depth, out), inner(self, x, cod, out));
                let (e, dims) = (self.write(e, depth, out), self.all(dims, depth, out));
                let (f, args) = (self.write(f, depth, out), self.all(args, depth, out));
                let (from, front) = (cx.depth, self.el.matches.store.front);
                let (mut done, mut old) = (Vec::new(), Vec::new());
                let (ty, t) = (self.write(ty, depth, out), self.write(t, depth, out));
                let (ty, value) = (self.write(ty, depth, out), self.write(value, depth, out));
                let [a, b] = [placed.val, meant].map(|v| self.el.m.binder_of(v));
                let args =
                let args = self.all(args, depth, out);
                let at = self
                let binder = self.bound(x).class;
                let body = inner(self, x, body, out);
                let body = inner(self, x, body, out);
                let body = inner(self, x, body, out);
                let calls = |it: &(_, u32)| {
                let computed = self.el.computed_for_a_form(self.cx, k, v, Val::NONE);
                let cx = self.before_the_faces.unwrap_or(self.cx.k);
                let f = self.value_of(f);
                let fields = self.all(fields, depth, out);
                let fields = self.all(fields, depth, out);
                let keeps = self.face == antt_values::Subst::ID;
                let l = m.inst_level(l, levels);
                let level = self.bound(x).level;
                let ls = m.inst_levels(m.terms.levels_at(t)?, levels);
                let open = el.is_not_to_be_admitted();
                let place = if level < out.prefix {
                let put = |_: &mut Machine, l: u32| Some(args[l as usize]);
                let r = self.value_of(r);
                let r = self.write(r, depth, out);
                let renamed = &mut self.el.matches.store.renamed;
                let rest = self.node(E::Renamed(Run(pairs.0 + 2, pairs.1), body));
                let shared = self.el.m.outer(cx, from.min(front));
                let tm = computed.and_then(|t| self.el.m.relocate(t, k.depth, out, renamed));
                let tm = place.map(|place| self.el.mk(Node::Var(depth - 1 - place)));
                let tm = self.emit(t, self.cx.depth());
                let tm = self.relocated(tm, from, out);
                let tm = tm.map(|t| self.el.m.as_computed(t));
                let tm = tm.or_else(|| self.el.m.read(out, v).ok()).or_else(|| {
                let to = out
                let v = self.el.eval(self.cx, tm);
                old.into_iter().rev().for_each(|was| Self::back(was, out));
                placed.filter(|it| [it.val, meant].iter().all(|v| v.tag() == Tag::Var))
                placed.find(|it| it.level == level),
                self.el.m.apps(f, args)
                self.el.m.at_level(it.cx.env, level),
                self.el.m.out().lam(name, binder, body)
                self.el.m.out().let_in(name, ty, value, body)
                self.el.m.out().named(Node::ExtLam(body), &[name])
                self.el.m.out().pi(name, dom, cod)
                self.el.m.proj(r, label)
                self.el.mk(Node::App(f, &args))
                self.el.mk(Node::Con(c, &fields))
                self.el.mk(Node::ExtApp(e, &dims))
                self.el.mk(Node::Proj(r, label))
                self.el.mk(Node::Rec(labels, &fields))
                self.el.mk(Node::RecTy(labels, &done))
                self.el.mk(Node::The(ty, t))
                self.or_none(tm)
                self.or_none(tm)
                self.or_none(tm)
                self.stamped(depth, out);
                self.stamped(depth, out);
                self.under(self.var_at(pairs, 0), to, out, |j, out| {
                self.under_all(dims, 0, depth, out, |j, depth, out| {
                Some(m.out().mk(Node::Type(l)))
                Some(match (node, prim) {
                tm: t,
                true => methods.next().expect("a method for each constructor"),
                v
                {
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
                };
                };
            (out.stamp, out.dst) = (self.el.m.stamp(), depth);
            (takes, body)
            );
            .collect()
            .iter()
            .map(|k| self.write(self.nth(run, k), depth, out))
            .map_or(Node::Star, |it| Node::Record(it.unit, l));
            .or_else(|| {
            .prim()
            .try_fold(method, |t, binder| match self.read(t) {
            0 => self.closed(body),
            _ = self
            _ => self.el.mk(n),
            _ => self.node(E::Body(takes, body)),
            _ => unreachable!("a binder"),
            _ => {
            args.push(match self.computes(head, data.cons[k].sort) {
            At {
            body = self.el.mk(Node::ExtLam(body));
            E::App(f, args) => {
            E::App(f, args) => {
            E::At(_, v) if v != Val::NONE => v,
            E::At(At { tm, cx }, _) => {
            E::Body(..) => unreachable!("a body stands at its arguments"),
            E::BodyAt(body, args) => {
            E::Con(c, fields) => {
            E::Ext(dims, names, family, faces) => {
            E::ExtApp(e, dims) => {
            E::ExtLam(x, name, body) => {
            E::Lam(x, name, body) => {
            E::Let(x, name, ty, value, body) => {
            E::Pi(x, name, dom, cod) => {
            E::Proj(r, label) => {
            E::Proj(r, label) => {
            E::Quote(v, _) => v,
            E::Quote(v, k) => {
            E::Rec(labels, fields) => {
            E::RecTy(labels, binders, parts) => {
            E::Renamed(pairs, body) => {
            E::The(_, t) => self.value_of(t),
            E::The(ty, t) => {
            E::Var(x) => self.bound(x).val,
            E::Var(x) => x,
            E::Var(x) => {
            if let Some(placed) =
            j.under(x, depth, out, |j, out| j.write(body, depth + 1, out))
            j.under_all(xs, k + 1, depth + 1, out, f)
            let (meant, placed) = (
            let (takes, body) = self.el.m.terms.lams(whole);
            let body = self.at_levels(body, levels, diag);
            let level = it.cx.depth - 1 - x;
            let mut placed = self
            let whole = (self.el.m.body_text(d, Default::default()))
            node => {
            Node::App(..) if let Some((_, by)) = call_of(m, m.terms.head_of(t)) => Some(by),
            Node::Def(..)
            Node::Type(l) => {
            None => out.extra.remove(level),
            return f(self, depth, out);
            return v.text;
            self.el.matches.bodies.insert(key, (takes, body));
            self.el.mk(Node::Star)
            Some(place) => out.extra.level(level, place),
            t = match self.read(t) {
            val,
            {
            | Node::Data(..)
            | Node::Elim(..) => self.el.m.reference(n),
            | Node::PathCon(..)
            | Node::Record(..)
            |j: &Self| matches!(j.read(v.text), E::At(it, _) if j.el.m.terms.var(it.tm).is_some());
            |m: &Machine, f| diag.filter(|it| m.terms.def(f).is_some_and(|d| d.0 == it.0));
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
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
            });
            },
            };
        &mut self,
        &mut self,
        (0..run.1 - run.0)
        (out.prefix, out.src) = (depth, self.el.matches.store.top.max(self.cx.depth()));
        (out.prefix, out.stamp) = (prefix, 0);
        (out.prefix, out.stamp) = (prefix.min(level) + stays, 0);
        (prefix, level, out.extra.level(level, place))
        ))
        // (a name for a variable is written as that variable)
        args.extend(self.motives(head));
        binders
        depth: u32,
        el.m.relocate(tm, from, out, &mut el.matches.store.renamed)
        f: impl FnOnce(&mut Self, &mut Ren) -> R,
        f: impl FnOnce(&mut Self, u32, &mut Ren) -> R,
        for _ in 0..data.cons[k].dims {
        for k in 0..data.cons.len() {
        for x in Vec::from_iter(self.el.m.free(it.tm, false)) {
        found
        if out.stamp == 0 || out.dst != depth {
        if v.text != T::NONE && !(v.val.tag() == Tag::Var && name(self)) {
        if xs.0 + k == xs.1 {
        k: u32,
        let (binders, parts) = (self.vars(binders), self.run(parts));
        let (data, mut methods) = (self.el.m.data(head.sort.0), methods.into_iter());
        let (data, none) = (self.el.m.data(d), self.places(0));
        let (level, front) = (self.bound(x).level, self.el.matches.store.front);
        let (takes, body) = known.unwrap_or_else(|| {
        let all = Vec::from_iter(xs.into_iter().map(|x| self.node(E::Var(x))));
        let args = loop {
        let call_of =
        let con = self.el.m.con_ref(c);
        let cx = antt_values::Cx::empty(self.cx.k.env.lv);
        let data = self.el.m.data(con.data);
        let el = &mut *self.el;
        let elim = self.closed(elim);
        let elim = self.eliminator(head.sort, &levels);
        let found = f(self, out);
        let from = lists.len();
        let inner = |j: &mut Self, x, body, out: &mut Ren| {
        let key = (d, levels, diag.map(|it| it.1));
        let known = self.el.matches.bodies.get(&key).copied();
        let l = self.levels(&[l]);
        let labels = self.places(parts.len());
        let levels = [&head.levels[..], &[head.motive_level]].concat();
        let levels = self.levels(levels);
        let levels = self.levels(levels);
        let lists = &mut self.el.matches.store.lists;
        let method = self.el.m.out().lams(takes as u32, body);
        let method = self.nth(args, (data.params.len() + data.sorts.len()) as u32 + con.at);
        let mut args = head.ps.clone();
        let mut body = self.el.mk(Node::Rec(none, &[]));
        let mut out = Ren::own(self.cx.k);
        let name =
        let nodes = &mut self.el.matches.store.nodes;
        let prefix = out.prefix;
        let prim = self.prim();
        let recs = &data.info().cons[k].recs;
        let stays = u32::from(level == prefix && level == place);
        let t = self.reference(n);
        let takes = recs.len() + recs.iter().flatten().count();
        let text = self.here_tm(tm, val);
        let unit = self
        let val = self.amb(v.val);
        let was = Self::place(level, place, out);
        let written = self.el.matches.store.written.get(&t.0);
        let x = self.var_at(xs, k);
        lists.extend(ts);
        match n {
        match old {
        match self.read(self.nth(run, k)) {
        match self.read(t) {
        match takes {
        match written.map_or(self.read(t), |&it| E::At(it, Val::NONE)) {
        nodes.push(e);
        out.extra.extend((level + 1..prefix).map(|l| (l, l)));
        out: &mut Ren,
        out: &mut Ren,
        place: u32,
        Run(from as u32, narrow(lists.len()))
        self.app(elim, args)
        self.closed(method)
        self.closed(t)
        self.el.m.elim_node(d, sort, levels)
        self.el.m.holds_beside(2 * size_of::<E>());
        self.el.m.levels(ls)
        self.el.m.meter.probe();
        self.el.m.meter.probe();
        self.el.m.meter.probe();
        self.el.m.meter.walk(1);
        self.el.m.rewrite(t, &mut |m, t, _| match m.node(t) {
        self.el.matches.store.binders[x.0 as usize]
        self.el.matches.store.front = depth;
        self.el.matches.store.front = front.min(level);
        self.el.matches.store.front = front;
        self.el.matches.store.lists[(run.0 + k) as usize]
        self.el.matches.store.nodes[t.0 as usize - 1]
        self.el.matches.store.placed.pop();
        self.el.matches.store.placed.push(x);
        self.el.positions(n)
        self.m.out().positions(n)
        self.node(E::At(
        self.node(E::At(At { tm: t, cx }, Val::NONE))
        self.node(E::Quote(val, self.cx.k))
        self.node(E::RecTy(labels, binders, parts))
        self.reference(unit)
        self.run(all)
        self.under(x, depth, out, |j, out| {
        self.write(t, depth, &mut out)
        Self::back(was, out);
        sort == head.sort.1 || head.siblings.iter().any(|it| it.0.1 == sort)
        T(nodes.len() as u32)
        t.unwrap_or_else(|| {
        V { val, text }
        x: X,
        xs: Run,
        }
        }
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
        });
        };
        };
        };
    ) -> R {
    ) -> R {
    /// `0`, `1`, …
    /// a pattern has given the name
    /// A term of the elaborator's, under the context in hand.
    /// A term that names no variable.
    /// a term, and its value if that is at hand
    /// a value, to be read back in this context
    /// above the level of every binder
    /// binders (as `Var`s, or none), types
    /// definition.
    /// dimensions (as `Var`s), the family, then face and value by turns
    /// From here on the level is written at this place. Returns what `back` takes.
    /// In the audit: each variable of the text is the one of the binder that is written for its level.
    /// of nodes that are evaluated as terms, under no face, as far as they were asked for
    /// Of the outermost eliminator in `t`: what stands in the method of `c`, under these binders; none: any.
    /// one dimension of an extension type's abstraction
    /// the binder for which it stands
    /// the binders beneath which it is
    /// the body of a closed function of so many arguments, which is written out at them
    /// The definition as its body at its arguments, with the eliminator for `J` (matches 9.1). `diag`: this term for the call of that
    /// The eliminator at its parameters, motives and methods. A sort that computes nothing has trivial methods.
    /// the first term that was written for a node
    /// The labels `0`, `1`, …
    /// the levels below it are those of the context in which a term is being written
    /// the second of each pair for the first
    /// The term under the first `depth` entries of the context, beyond which it names nothing.
    /// Under the binders of the run from the k-th on.
    /// What is not to be admitted may hold a call as it is written, which has no term outside.
    /// What the author wrote, with its value.
    App(T, Run),
    At(At, Val),
    Binder, ConId, DataId, DefId, Exact, Labels, Level, Levels, Machine, Name, Node, Ren, Tag, Tm,
    Body(u32, Tm),
    BodyAt(Tm, Run),
    Con(ConId, Run),
    Ext(Run, Labels, T, Run),
    ExtApp(T, Run),
    ExtLam(X, Name, T),
    fn all(&mut self, run: Run, depth: u32, out: &mut Ren) -> Vec<Tm> {
    fn at_levels(&mut self, t: Tm, levels: Levels, diag: Option<(DefId, Tm)>) -> Tm {
    fn back((prefix, level, old): (u32, u32, Option<u32>), out: &mut Ren) {
    fn names_its_binders(&mut self, it: At) {
    fn nth(&self, run: Run, k: u32) -> T {
    fn or_none(&mut self, t: Option<Tm>) -> Tm {
    fn place(level: u32, place: u32, out: &mut Ren) -> (u32, u32, Option<u32>) {
    fn reference(&mut self, n: Node<'_>) -> Tm {
    fn relocated(&mut self, tm: Tm, from: u32, out: &Ren) -> Option<Tm> {
    fn stamped(&mut self, depth: u32, out: &mut Ren) {
    fn under<R>(
    fn under_all<R>(
    fn var_at(&self, run: Run, k: u32) -> X {
    fn write(&mut self, t: T, depth: u32, out: &mut Ren) -> Tm {
    front: u32,
    Lam(X, Name, T),
    Let(X, Name, T, T, T),
    lists: Vec<T>,
    nodes: Vec<E>,
    Pi(X, Name, T, T),
    placed: Vec<X>,
    Proj(T, Name),
    pub binders: Vec<Bound>,
    pub class: Binder,
    pub fn bound(&self, x: X) -> Bound {
    pub fn cases(&mut self, head: &ElimHead<K>, methods: Vec<T>) -> T {
    pub fn closed(&mut self, t: Tm) -> T {
    pub fn computes(&self, head: &ElimHead<K>, sort: u32) -> bool {
    pub fn constant(&mut self, n: Node<'_>) -> T {
    pub fn eliminator(&mut self, (d, sort): (DataId, u32), levels: &[Level]) -> Tm {
    pub fn emit(&mut self, t: T, depth: u32) -> Tm {
    pub fn here_tm(&mut self, t: Tm, val: Val) -> T {
    pub fn levels(&mut self, ls: &[Level]) -> Levels {
    pub fn method_of(&self, mut t: T, c: ConId, binders: &[Option<X>]) -> Option<T> {
    pub fn node(&mut self, e: E) -> T {
    pub fn places(&mut self, n: usize) -> Labels {
    pub fn positions(&mut self, n: usize) -> Labels {
    pub fn quote_tm(&mut self, v: V) -> T {
    pub fn read(&self, t: T) -> E {
    pub fn run(&mut self, ts: impl IntoIterator<Item = T>) -> Run {
    pub fn sigma_tm(&mut self, binders: Vec<X>, parts: Vec<T>) -> T {
    pub fn trivial_method(&mut self, d: DataId, k: usize) -> T {
    pub fn unit_type(&mut self, l: Level) -> Tm {
    pub fn value_of(&mut self, t: T) -> Val {
    pub fn vars(&mut self, xs: impl IntoIterator<Item = X>) -> Run {
    pub fn written(&mut self, tm: Tm, val: Val) -> V {
    pub fn written_out(&mut self, d: DefId, levels: &[Level], diag: Option<(DefId, Tm)>) -> T {
    pub level: u32,
    pub like: Option<X>,
    pub name: Name,
    pub named: bool,
    pub renamed: Exact<2>,
    pub top: u32,
    pub val: Val,
    Quote(Val, antt_values::Cx),
    Rec(Labels, Run),
    RecTy(Labels, Run, Run),
    Renamed(Run, T),
    The(T, T),
    Val, narrow,
    values: Map<u32, Val>,
    Var(X),
    written: Map<u32, At>,
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Emitted terms: a tree over the match's binders, written once where it is wanted.
/// A run of `Store::lists`.
/// What the matches in progress have made.
impl crate::El<'_, '_> {
impl Judge<'_, '_, '_> {
pub enum E {
pub struct Bound {
pub struct Run(u32, u32);
pub struct Store {
use antt_matches::sem::{ElimHead, Sem};
use antt_values::At;
use antt_values::hash::Map;
use antt_values::{
use super::{Judge, K, T, V, X};
}
}
}
}
}
};
