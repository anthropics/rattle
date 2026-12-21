



























                        bound = true;
                        plan.closed(self.tc, &mut self.kit, asked, &it.by)
                        Plan::of(self.tc, asked, &it.by)
                        todo.extend(it.facts.iter().map(|it| (it.2, None, true)));
                        todo.extend(sides.map(|it| (it, None, bound)));
                    (body, depth) = (rest, depth + 1);
                    (Some(plan), all)
                    (w.named).extend((!self.is_a_name(v) && named.insert(Ok(v))).then_some(Ok(v)));
                    (w.named).extend((bound && named.insert(Err(*e))).then_some(Err(*e)));
                    (w.shared).refutation(by, (asked, &it.by, &plan), at, &proofs)
                    args.push(self.tc.m.out().lam(h, Binder::Term, body));
                    continue;
                    continue;
                    continue;
                    continue;
                    if !matches!(self.proofs.nodes[no.0 as usize], Node::Refuted(_)) =>
                    if end.is_some() && !plan.follows() {
                    it.asked((&self.known.exs, None), |asked| {
                    let all = plan.atoms().to_vec();
                    let at = |end: End| it.facts.iter().position(|it| denies(end, it));
                    let body = self.term_under(w, case, depth);
                    let denies = |end: End, it: &(_, _, Pf)| matches!(self.proofs.nodes[it.2.0 as usize], Node::Own(it) if it == end.denied);
                    let goal = end.and_then(|end| end.says.zip(at(end)));
                    let plan = it.asked((exs, goal), |asked| Plan::of(self.tc, asked, &it.by));
                    let sides = end.sides.map(|it| self.term(w, it, depth));
                    let v = self.shown(Atom(x));
                    let wanted = bound && !self.is_a_name(v) && named.insert(Ok(v));
                    let written = it.asked((&self.known.exs, None), |asked| {
                    lets.push([ty, it].map(|it| self.term(w, it, depth)));
                    names.insert(*name);
                    proof = self.pf(Node::Let(name, ty, it, proof));
                    return self.put_to(w, written, &facts, depth);
                    return self.term(w, no, depth);
                    self.names_in(it, &mut seen, &mut names);
                    self.tc.app(self.kit.le.1, &sides)
                    todo.extend(sides.map(|it| (it, None, bound)));
                    todo.extend(sides.map(|it| (it, None, bound)));
                    unreachable!("a sum")
                    w.levels.insert(name, depth);
                    w.named.extend(wanted.then_some(Ok(v)));
                    }
                    })
                    });
                && all.iter().all(|&x| self.stays_folded(Atom(x)));
                &Node::Number(v) => {
                *(w.values.entry(v)).or_insert_with(|| self.tc.m.quote(w.cx, v))
                *it
                0 => t,
                _ => continue,
                _ => self.tc.m.shift(t, depth - at),
                args.push(self.tc.m.out().lam(Name(0), Binder::Term, goal));
                args.push(self.term(w, on, depth));
                continue;
                end
                for case in cases {
                for x in all {
                if !shared {
                if let Node::Own(name) = node {
                if names.contains(&name) {
                it => return matches!(it, View::Var(_) | View::Nat(_)),
                let (both, at) = ((&self.known.exs, a, b), (w.rho, depth));
                let (by, at) = ((&mut *self.tc, &mut self.kit), (w.rho, depth));
                let (mut lets, mut body, mut depth) = (Vec::new(), proof, depth);
                let (name, ty, it) = self.proofs.shared[k];
                let (plan, shared) = w.plans.remove(&proof).unwrap_or_default();
                let [a, b] = end.sides.map(|it| self.term(w, it, depth));
                let [a, b] = sides.map(|it| self.term(w, it, depth));
                let [path, by] = [path, by].map(|it| self.term(w, it, depth + 1));
                let a = self.number_term(w, a);
                let along = self.tc.mk(Tn::ExtApp(path, &[i]));
                let args = Vec::from_iter(args.into_iter().map(|it| self.term(w, it, depth)));
                let body = self.term(w, body, depth);
                let body = self.term_under(w, (name, body), depth);
                let both = [a, b].map(|it| self.number_term(w, it));
                let both = [a, b].map(|it| self.number_term(w, it));
                let both = self.kit.call(self.tc, K::Mul, &[along, by]);
                let bound = |body, [ty, it]: [Tm; 2]| self.tc.m.out().let_in(h, ty, it, body);
                let elim = m.elim_node(d, sort, levels);
                let f = self.term(w, f, depth);
                let facts = Vec::from_iter(it.facts.iter().map(|it| it.2));
                let fields = Vec::from_iter(all.iter().map(|it| self.term(w, it.1, depth)));
                let goal = self.term(w, goal, depth + 1);
                let i = self.tc.m.out().var(0);
                let it = self.term(w, it, depth + 1);
                let it = self.term(w, it, depth);
                let it = self.term(w, it, depth);
                let it = write::equal(self.tc, &mut self.kit, &self.known.exs, a, b);
                let labels = self.tc.m.out().labels(&labels);
                let labels = Vec::from_iter(all.iter().map(|it| it.0));
                let levels = [m.terms.levels(lv.levels()), &[m.level_nat(0)]].concat();
                let levels = m.levels(&levels);
                let m = &mut *self.tc.m;
                let mut args = Vec::from_iter(params.iter().map(|v| self.value(w, v, depth)));
                let no = it.asked((&self.known.exs, None), |asked| {
                let no = self.tc.m.out().lam(h, Binder::Term, no);
                let no = self.term_under(w, (end.denied, no), depth);
                let node = &self.proofs.nodes[it.0 as usize];
                let outer = std::mem::replace(&mut w.end, end);
                let plan = plan.unwrap_or_else(|| {
                let plan = w.plans.get(&no).and_then(|it| it.0.as_ref());
                let proof_of = |&f: &usize| self.term(w, facts[f], depth);
                let proofs = Vec::from_iter(plan.facts.iter().map(proof_of));
                let Some(end) = w.end.filter(|_| !plan.is_some_and(Plan::follows)) else {
                let t = self.tc.app(f, &args);
                let t = self.tc.mk(Tn::Proj(it, label));
                let t = self.term(w, it, depth);
                let v = self.shown(Atom(it));
                let View::Data(d, sort, lv, params) = self.tc.m.view(ty) else {
                lets.into_iter().rev().fold(body, bound)
                no
                Node::Closes(no)
                Node::End => {
                Node::Ex(e) => {
                Node::Refuted(it) => {
                Node::Same(a, b) => (None, Shared::atoms_of(self.tc, exs, *a, *b)),
                None => self.kit.bottom.1,
                self.kit.call(self.tc, K::Add, &both)
                self.kit.call(self.tc, K::ByContra, &[a, b, no])
                self.kit.call(self.tc, K::Mul, &both)
                self.kit.path(self.tc, a, b)
                self.put_to(w, it, &[], depth)
                self.tc.app(elim, &args)
                self.tc.m.out().lam(h, Binder::Term, body)
                self.tc.m.reduced(t)
                self.tc.m.reduced(t)
                self.tc.mk(Tn::Con(c, &[it]))
                self.tc.mk(Tn::Con(self.kit.suc, &[a]))
                self.tc.mk(Tn::Rec(labels, &fields))
                self.tc.path(both)
                self.tc.path(it)
                self.toil(1);
                Some(end) => {
                t
                todo.extend(node.parts());
                View::Proj(of, _) => v = of,
                w.end = outer;
                w.plans.insert(proof, (Some(plan), true));
                w.shared.equal((self.tc, &mut self.kit), both, at)
                w.shared.takes(&all);
                while let Node::Let(name, ty, it, rest) = self.proofs.nodes[body.0 as usize] {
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
                });
                });
                };
                };
            any |= shares;
            cx,
            end: None,
            Err(e) => self.number_term(w, e),
            exs,
            facts: &Vec::from_iter(self.facts.iter().map(|it| it.1)),
            false => Node::Ex(self.number(cx, v, false)),
            for k in (0..self.proofs.shared.len()).rev() {
            goal,
            if !seen.insert((at, bound)) {
            if seen.insert(it) {
            if shares {
            let (atoms, rho) = (w.shared.atoms().to_vec().into_iter(), w.rho);
            let (mut seen, mut names) = (Set::default(), Set::default());
            let (node, exs) = (&self.proofs.nodes[at.0 as usize], &self.known.exs);
            let (plan, all) = match node {
            let atoms = Vec::from_iter(atoms.map(|x| self.atom_term(&mut w, x, rho)));
            let binds = bound || matches!(node, Node::Lam(..) | Node::Cases(..));
            let inner = if let Node::Ends(it, _) = node {
            let shares = plan.as_ref().is_none_or(Plan::may_share)
            let sides = end.into_iter().flat_map(|it: End| it.sides);
            lets.push([self.kit.nat.1, self.named_or_written(&mut w, it, level)]);
            lets.push(w.shared.environment(self.tc, &mut self.kit, &atoms));
            level_of: Map::default(),
            levels: Map::default(),
            match self.tc.m.view(v) {
            named: Vec::new(),
            Node::App(f, args) => [&[*f], &args[..]].concat(),
            Node::App(f, args) => {
            Node::Cases(_, goal, [a, b], on) => vec![*goal, a.1, b.1, *on],
            Node::Cases(ty, goal, cases, on) => {
            Node::Closes(no) => {
            Node::Con(c, it) => {
            Node::End => match w.end {
            Node::End | Node::Number(_) => Vec::new(),
            Node::Ends(_, it) => vec![*it],
            Node::Ends(end, it) => {
            Node::Equal(sides) => {
            Node::Ex(e) => self.named_or_written(w, Err(e), depth),
            Node::Lam(name, body) => {
            Node::Let(..) => {
            Node::Let(_, ty, it, body) => vec![*ty, *it, *body],
            Node::Own(name) => self.tc.m.out().var(depth - 1 - w.levels[&name]),
            Node::Proj(it, _) | Node::Con(_, it) | Node::Lam(_, it) => vec![*it],
            Node::Proj(it, label) => {
            Node::Rec(all) => all.iter().map(|it| it.1).collect(),
            Node::Rec(all) => {
            Node::Refl(it) => {
            Node::Refl(it) | Node::Closes(it) => vec![*it],
            Node::Refuted(it) => it.facts.iter().map(|it| it.2).collect(),
            Node::Refuted(it) => {
            Node::Same(a, b) => {
            Node::Same(a, b) if w.plans[&proof].1 => {
            Node::Times(a, b) | Node::Equal([a, b]) => vec![*a, *b],
            Node::Times(path, by) => {
            Node::Tm(..) | Node::Val(_) | Node::Ex(_) | Node::Own(_) | Node::Same(..) => Vec::new(),
            Node::Tm(t, at) => match self.tc.m.terms.loose(t) {
            Node::Val(v) | Node::Number(v) => self.value(w, v, depth),
            numbers: Map::default(),
            Ok(v) => *(w.values.entry(v)).or_insert_with(|| self.tc.m.quote(w.cx, v)),
            plans: Map::default(),
            return known;
            return known;
            return self.tc.m.out().var(depth - 1 - level);
            rho: 0,
            rows: &|row| vec![(place(row).expect("a row that is used"), Int::ONE)],
            self.names_in(proof, &mut seen, &mut names);
            self.toil(1);
            shared: Shared::default(),
            todo.extend(node.parts().into_iter().rev().map(|it| (it, inner, binds)));
            true => Node::Number(v),
            v = self.tc.m.open(v);
            values: Map::default(),
            vars: &self.unknowns,
            w.level_of.insert(it, level);
            w.plans.insert(at, (plan, shares));
            write::Node::Add(a, b) => {
            write::Node::At(it) => {
            write::Node::Mul(a, b) => {
            write::Node::Num(n) => self.tc.numeral(&n),
            write::Node::Suc(a) => {
            || matches!(self.tc.m.view(v), View::Call(d, ..) if self.kit.operation(d).is_some())
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            } else if bound {
            } else {
            },
            },
            };
            };
        !v.waits()
        &self,
        (exs, goal): (&write::Exs, Option<(Says, usize)>),
        (it, self.pf(Node::Own(it)))
        (lets.into_iter()).rfold(body, |body, [ty, it]| self.tc.mk(Tn::Let(ty, it, body)))
        any
        args.extend(it.facts.iter().map(|&k| self.term(w, facts[k], depth)));
        for (it, level) in std::mem::take(&mut w.named).into_iter().zip(cx.depth..) {
        if !self.proofs.shared.is_empty() {
        if let Some(&known) = self.proofs.numbers.get(&v) {
        if let Some(&known) = w.numbers.get(&e) {
        if let Some(level) = w.level_of.get(&it) {
        if shares {
        it
        it
        let ((name, it), ty) = (self.own(), self.pf(Node::Val(ty)));
        let (mut todo, mut seen, mut any) = (vec![(proof, None, false)], Set::default(), false);
        let (shares, mut lets) = (self.planned(&mut w, proof), Vec::new());
        let body = self.term(&mut w, proof, cx.depth + lets.len() as u32);
        let h = self.tc.m.name("h");
        let head = self.kit.call(self.tc, k, &[]);
        let head = self.pf(Node::Tm(head, 0));
        let it = Own(self.proofs.owns);
        let it = self.pf(node);
        let mut args = Vec::from_iter(it.atoms.iter().map(|&x| self.atom_term(w, x, depth)));
        let mut named = Set::default();
        let mut todo = vec![proof];
        let mut w = Writing {
        let node = match self.is_short(v) {
        let place = |row| self.facts.binary_search_by_key(&row, |it| it.0);
        let t = match it {
        let t = match self.known.exs.node(e).clone() {
        let v = self.shown(Atom(it));
        let v = self.shown(it);
        let v = self.tc.m.open(v);
        loop {
        match self {
        match self.proofs.nodes[proof.0 as usize].clone() {
        Pf(self.proofs.nodes.len() as u32 - 1)
        self.enters(cx);
        self.named_or_written(w, Ok(v), depth)
        self.pf(Node::App(head, args.to_vec()))
        self.proofs.nodes.push(node);
        self.proofs.numbers.insert(v, it);
        self.proofs.owns += 1;
        self.proofs.shared.push((name, ty, proof));
        self.tc.app(it.term, &args)
        self.tc.m.deeper();
        self.tc.m.meter.probe();
        self.tc.m.shift(t, depth - w.cx.depth)
        self.term(w, body, depth + 1)
        self.value(w, v, depth)
        t
        w.levels.insert(name, depth);
        w.numbers.insert(e, t);
        w.rho = cx.depth + lets.len() as u32;
        while let Some((at, end, mut bound)) = todo.pop() {
        while let Some(it) = todo.pop() {
        work(&Asked {
        work: impl FnOnce(&Asked) -> T,
        }
        }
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
        };
        };
        };
        };
    ) -> T {
    /// a constructor with one field
    /// A name for the proof, of the type `ty`, which uses no name but those of earlier shared proofs.
    /// A new name, and the variable.
    /// a number: so, or over its atoms as they are shown
    /// A numeral, a variable or a field of one.
    /// a term under so many variables: of the call's context, or of one under the goal's binders
    /// a value of the context in which the proof is written, read back with its calls folded
    /// an equation of numbers, times a number
    /// At the depth of the context.
    /// conversion compares no such functions, and would solve no blank in them.
    /// of the proof names more of the context than numbers and facts: proofs at equal numbers are congruent.
    /// Splits whose cases end in this order, or else in ⊥; the type in which they end; a case, closed by a proof of ⊥.
    /// that a number equals itself
    /// that two numbers multiply out alike
    /// The kernel has nothing to unfold in it before it unfolds the theorems' own calls.
    /// The member of the kit, applied.
    /// the name, its type, what it stands for, and the body
    /// The names that occur in the proof.
    /// The number as a term: as it is written, unless that is long.
    /// The numbers that stand under a binder of the proof. They are bound next to the context, before the environment, so that no closure
    /// The order is denied case by case, so that what a case uses stands under no function into ⊥ where that can be helped:
    /// The proof as a term of `cx`. It uses no name but those of shared proofs.
    /// The type of a sum, in head form; the goal, which names no binder; the cases; the term that is taken apart.
    /// the type of an equation of numbers
    /// What is proved once and used often: its name, type and proof. [`Call::written`] binds those that the term uses, in this order.
    /// What the refutations use. Those that are marked stand in the shared environment, which has the level `rho`.
    /// Whether some refutation in the proof stands in the shared environment.
    /// ⊥; it is written only if the proof stands
    App(Pf, Vec<Pf>),
    Cases(Val, Pf, [(Own, Pf); 2], Pf),
    Closes(Pf),
    Con(ConId, Pf),
    cx: Cx,
    End,
    end: Option<End>,
    Ends(Option<End>, Pf),
    Equal([Pf; 2]),
    Ex(Ex),
    fn asked<T>(
    fn atom_term(&mut self, w: &mut Writing, it: u32, depth: u32) -> Tm {
    fn is_a_name(&mut self, mut v: Val) -> bool {
    fn named_or_written(&mut self, w: &mut Writing, it: Result<Val, Ex>, depth: u32) -> Tm {
    fn names_in(&mut self, proof: Pf, seen: &mut Set<Pf>, names: &mut Set<Own>) {
    fn number_term(&mut self, w: &mut Writing, e: Ex) -> Tm {
    fn parts(&self) -> Vec<Pf> {
    fn planned(&mut self, w: &mut Writing, proof: Pf) -> bool {
    fn put_to(&mut self, w: &mut Writing, it: write::Written, facts: &[Pf], depth: u32) -> Tm {
    fn stays_folded(&mut self, it: Atom) -> bool {
    fn term(&mut self, w: &mut Writing, proof: Pf, depth: u32) -> Tm {
    fn term_under(&mut self, w: &mut Writing, (name, body): (Own, Pf), depth: u32) -> Tm {
    fn value(&mut self, w: &mut Writing, v: Val, depth: u32) -> Tm {
    Lam(Own, Pf),
    Let(Own, Pf, Pf, Pf),
    level_of: Map<Result<Val, Ex>, u32>,
    levels: Map<Own, u32>,
    named: Vec<Result<Val, Ex>>,
    nodes: Vec<Node>,
    Number(Val),
    numbers: Map<Ex, Tm>,
    numbers: Map<Val, Pf>,
    Own(Own),
    owns: u32,
    plans: Map<Pf, (Option<Plan>, bool)>,
    Proj(Pf, Name),
    pub by: Refutation,
    pub denied: Own,
    pub facts: Vec<(usize, Says, Pf)>,
    pub fn by(&mut self, k: K, args: &[Pf]) -> Pf {
    pub fn own(&mut self) -> (Own, Pf) {
    pub fn pf(&mut self, node: Node) -> Pf {
    pub fn shared(&mut self, ty: Val, proof: Pf) -> Pf {
    pub fn written(&mut self, cx: Cx, mut proof: Pf) -> Tm {
    pub fn written_number(&mut self, cx: Cx, v: Val) -> Pf {
    pub says: Option<Says>,
    pub sides: [Pf; 2],
    pub unknowns: Rc<Vec<Ex>>,
    Rec(Vec<(Name, Pf)>),
    Refl(Pf),
    Refuted(Rc<Refuted>),
    rho: u32,
    Same(Ex, Ex),
    shared: Shared,
    shared: Vec<(Own, Pf, Pf)>,
    Times(Pf, Pf),
    Tm(Tm, u32),
    Val(Val),
    values: Map<Val, Tm>,
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Proofs with named binders, written out at the end: a split that is not needed is dropped, and no index has to move.
/// A name of ours, for a variable that [`Node::Lam`] or [`Node::Let`] binds.
/// A proof or another term, by its place in [`Proofs`].
/// A refutation, with the facts that it uses by their places among the solver's constraints, and what the unknowns stand for.
/// An order, the name of its denial, and what it says if the denial is used.
/// The writing of one proof: its context, the level of each name, and the terms of what names none, by depth.
impl Call<'_, '_, '_> {
impl Node {
impl Refuted {
pub enum Node {
pub struct End {
pub struct Own(pub u32);
pub struct Pf(pub u32);
pub struct Proofs {
pub struct Refuted {
struct Writing {
use antt_values::{Binder, ConId, Cx, Map, Name, Node as Tn, Set, Tm, Val, View};
use crate::int::Int;
use crate::linear::Refutation;
use std::rc::Rc;
use super::atoms::Atom;
use super::Call;
use super::kit::{K, Numerals};
use super::write::{self, Asked, Ex, Plan, Says, Shared};
}
}
}
}
}
}
}
}
