// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Emitted terms: a tree over the match's binders, written once where it is wanted.

use super::{Judge, K, T, V, X};
use antt_matches::sem::{ElimHead, Sem};
use antt_values::At;
use antt_values::hash::Map;
use antt_values::{
    Binder, ConId, DataId, DefId, Exact, Labels, Level, Levels, Machine, Name, Node, Ren, Tag, Tm,
    Val, narrow,
};

/// A run of `Store::lists`.
#[derive(Clone, Copy)]
pub struct Run(u32, u32);

#[derive(Clone, Copy)]
pub enum E {
    /// a term, and its value if that is at hand
    At(At, Val),
    /// a value, to be read back in this context
    Quote(Val, antt_values::Cx),
    Var(X),
    Lam(X, Name, T),
    Pi(X, Name, T, T),
    Let(X, Name, T, T, T),
    /// one dimension of an extension type's abstraction
    ExtLam(X, Name, T),
    /// dimensions (as `Var`s), the family, then face and value by turns
    Ext(Run, Labels, T, Run),
    ExtApp(T, Run),
    App(T, Run),
    /// binders (as `Var`s, or none), types
    RecTy(Labels, Run, Run),
    Rec(Labels, Run),
    Proj(T, Name),
    The(T, T),
    Con(ConId, Run),
    /// the second of each pair for the first
    Renamed(Run, T),
    /// the body of a closed function of so many arguments, which is written out at them
    Body(u32, Tm),
    BodyAt(Tm, Run),
}

#[derive(Clone, Copy)]
pub struct Bound {
    pub level: u32,
    pub class: Binder,
    pub val: Val,
    pub name: Name,
    /// a pattern has given the name
    pub named: bool,
    /// the binder for which it stands
    pub like: Option<X>,
}

/// What the matches in progress have made.
#[derive(Default)]
pub struct Store {
    pub binders: Vec<Bound>,
    nodes: Vec<E>,
    lists: Vec<T>,
    /// of nodes that are evaluated as terms, under no face, as far as they were asked for
    values: Map<u32, Val>,
    /// the first term that was written for a node
    written: Map<u32, At>,
    /// the levels below it are those of the context in which a term is being written
    front: u32,
    /// the binders beneath which it is
    placed: Vec<X>,
    /// above the level of every binder
    pub top: u32,
    pub renamed: Exact<2>,
}

impl crate::El<'_, '_> {
    /// The labels `0`, `1`, …
    pub fn positions(&mut self, n: usize) -> Labels {
        self.m.out().positions(n)
    }
}

impl Judge<'_, '_, '_> {
    pub fn node(&mut self, e: E) -> T {
        self.el.m.holds_beside(2 * size_of::<E>());
        let nodes = &mut self.el.matches.store.nodes;
        nodes.push(e);
        T(nodes.len() as u32)
    }

    pub fn read(&self, t: T) -> E {
        self.el.matches.store.nodes[t.0 as usize - 1]
    }

    pub fn run(&mut self, ts: impl IntoIterator<Item = T>) -> Run {
        let lists = &mut self.el.matches.store.lists;
        let from = lists.len();
        lists.extend(ts);
        Run(from as u32, narrow(lists.len()))
    }

    fn nth(&self, run: Run, k: u32) -> T {
        self.el.matches.store.lists[(run.0 + k) as usize]
    }

    pub fn bound(&self, x: X) -> Bound {
        self.el.matches.store.binders[x.0 as usize]
    }

    pub fn vars(&mut self, xs: impl IntoIterator<Item = X>) -> Run {
        let all = Vec::from_iter(xs.into_iter().map(|x| self.node(E::Var(x))));
        self.run(all)
    }

    fn var_at(&self, run: Run, k: u32) -> X {
        match self.read(self.nth(run, k)) {
            E::Var(x) => x,
            _ => unreachable!("a binder"),
        }
    }

    /// Of the outermost eliminator in `t`: what stands in the method of `c`, under these binders; none: any.
    pub fn method_of(&self, mut t: T, c: ConId, binders: &[Option<X>]) -> Option<T> {
        let args = loop {
            t = match self.read(t) {
                E::Lam(.., inner) | E::Let(.., inner) => inner,
                E::App(f, args) if matches!(self.read(f), E::At(..)) => break args,
                E::App(f, _) => f,
                _ => return None,
            };
        };
        let con = self.el.m.con_ref(c);
        let data = self.el.m.data(con.data);
        let method = self.nth(args, (data.params.len() + data.sorts.len()) as u32 + con.at);
        binders
            .iter()
            .try_fold(method, |t, binder| match self.read(t) {
                E::Lam(x, _, body) | E::ExtLam(x, _, body) if binder.is_none_or(|it| it == x) => {
                    Some(body)
                }
                _ => None,
            })
    }

    /// A term that names no variable.
    pub fn closed(&mut self, t: Tm) -> T {
        let cx = antt_values::Cx::empty(self.cx.k.env.lv);
        self.node(E::At(At { tm: t, cx }, Val::NONE))
    }

    pub fn constant(&mut self, n: Node<'_>) -> T {
        let t = self.reference(n);
        self.closed(t)
    }

    fn reference(&mut self, n: Node<'_>) -> Tm {
        match n {
            Node::Def(..)
            | Node::Data(..)
            | Node::Record(..)
            | Node::PathCon(..)
            | Node::Elim(..) => self.el.m.reference(n),
            _ => self.el.mk(n),
        }
    }

    /// A term of the elaborator's, under the context in hand.
    pub fn here_tm(&mut self, t: Tm, val: Val) -> T {
        self.node(E::At(
            At {
                tm: t,
                cx: self.cx.k,
            },
            val,
        ))
    }

    /// What the author wrote, with its value.
    pub fn written(&mut self, tm: Tm, val: Val) -> V {
        let text = self.here_tm(tm, val);
        V { val, text }
    }

    pub fn levels(&mut self, ls: &[Level]) -> Levels {
        self.el.m.levels(ls)
    }

    pub fn quote_tm(&mut self, v: V) -> T {
        // (a name for a variable is written as that variable)
        let name =
            |j: &Self| matches!(j.read(v.text), E::At(it, _) if j.el.m.terms.var(it.tm).is_some());
        if v.text != T::NONE && !(v.val.tag() == Tag::Var && name(self)) {
            return v.text;
        }
        let val = self.amb(v.val);
        self.node(E::Quote(val, self.cx.k))
    }

    /// `0`, `1`, …
    pub fn places(&mut self, n: usize) -> Labels {
        self.el.positions(n)
    }

    pub fn sigma_tm(&mut self, binders: Vec<X>, parts: Vec<T>) -> T {
        let labels = self.places(parts.len());
        let (binders, parts) = (self.vars(binders), self.run(parts));
        self.node(E::RecTy(labels, binders, parts))
    }

    pub fn eliminator(&mut self, (d, sort): (DataId, u32), levels: &[Level]) -> Tm {
        let levels = self.levels(levels);
        self.el.m.elim_node(d, sort, levels)
    }

    /// The eliminator at its parameters, motives and methods. A sort that computes nothing has trivial methods.
    pub fn cases(&mut self, head: &ElimHead<K>, methods: Vec<T>) -> T {
        let levels = [&head.levels[..], &[head.motive_level]].concat();
        let elim = self.eliminator(head.sort, &levels);
        let elim = self.closed(elim);
        let mut args = head.ps.clone();
        args.extend(self.motives(head));
        let (data, mut methods) = (self.el.m.data(head.sort.0), methods.into_iter());
        for k in 0..data.cons.len() {
            args.push(match self.computes(head, data.cons[k].sort) {
                true => methods.next().expect("a method for each constructor"),
                false => self.trivial_method(head.sort.0, k),
            });
        }
        self.app(elim, args)
    }

    pub fn computes(&self, head: &ElimHead<K>, sort: u32) -> bool {
        sort == head.sort.1 || head.siblings.iter().any(|it| it.0.1 == sort)
    }

    pub fn trivial_method(&mut self, d: DataId, k: usize) -> T {
        let (data, none) = (self.el.m.data(d), self.places(0));
        let mut body = self.el.mk(Node::Rec(none, &[]));
        for _ in 0..data.cons[k].dims {
            body = self.el.mk(Node::ExtLam(body));
        }
        let recs = &data.info().cons[k].recs;
        let takes = recs.len() + recs.iter().flatten().count();
        let method = self.el.m.out().lams(takes as u32, body);
        self.closed(method)
    }

    pub fn unit_type(&mut self, l: Level) -> Tm {
        let l = self.levels(&[l]);
        let unit = self
            .prim()
            .map_or(Node::Star, |it| Node::Record(it.unit, l));
        self.reference(unit)
    }

    /// The definition as its body at its arguments, with the eliminator for `J` (matches 9.1). `diag`: this term for the call of that
    /// definition.
    pub fn written_out(&mut self, d: DefId, levels: &[Level], diag: Option<(DefId, Tm)>) -> T {
        let levels = self.levels(levels);
        let key = (d, levels, diag.map(|it| it.1));
        let known = self.el.matches.bodies.get(&key).copied();
        let (takes, body) = known.unwrap_or_else(|| {
            let whole = (self.el.m.body_text(d, Default::default()))
                .expect("a derived definition has its body");
            let (takes, body) = self.el.m.terms.lams(whole);
            let body = self.at_levels(body, levels, diag);
            self.el.matches.bodies.insert(key, (takes, body));
            (takes, body)
        });
        match takes {
            0 => self.closed(body),
            _ => self.node(E::Body(takes, body)),
        }
    }

    fn at_levels(&mut self, t: Tm, levels: Levels, diag: Option<(DefId, Tm)>) -> Tm {
        let prim = self.prim();
        let call_of =
            |m: &Machine, f| diag.filter(|it| m.terms.def(f).is_some_and(|d| d.0 == it.0));
        self.el.m.rewrite(t, &mut |m, t, _| match m.node(t) {
            Node::App(..) if let Some((_, by)) = call_of(m, m.terms.head_of(t)) => Some(by),
            Node::Type(l) => {
                let l = m.inst_level(l, levels);
                Some(m.out().mk(Node::Type(l)))
            }
            node => {
                let ls = m.inst_levels(m.terms.levels_at(t)?, levels);
                Some(match (node, prim) {
                    (Node::Def(d, _), Some(prim)) if d == prim.j => m.elim_node(prim.id, 0, ls),
                    _ => m.at_levels(t, ls),
                })
            }
        })
    }

    pub fn value_of(&mut self, t: T) -> Val {
