// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! From the graph of a proof to a term.
//!
//! The term is first built *loosely*: as a term of the call's context, in which a variable that the proof binds is a *slot*, an
//! index past that context that stays the same under every binder of the proof. So equal parts are one node wherever they stand.
//! place.rs binds those that are repeated, and turns slots into variables.

mod cases;
mod paths;
mod place;

use super::proof::{Bound, Of, P, Pf, V};
use super::terms::{Head, N};
use super::told::Outside;
use super::trail::and_defaults;
use super::trail::kept;
use super::{Search, Stop, Try};
use crate::omega::write;
use crate::tc::within;
use antt_values::{Binder, Map, Name, Node, Ren, Scope, Set, Tm, Val, View};

// The marks of the nodes that only loose terms have. Each names a slot, the first if no other, so that it is seen to be loose.
/// [slot, body]: the body under a binder
const UNDER: u32 = 0;
/// [type, start, end]: a path type
const PATH: u32 = 1;
/// [type, value]: a value that does not tell its type
const AS: u32 = 2;
/// [body, number]: the body of a run of binders, whose type may be known
const HERE: u32 = 3;
/// From so many nodes on, the parts of a value are looked at one by one.
const HEAVY: u8 = 12;
/// The steps in which to write the type of such a part.
const A_TYPE: u64 = 5_000;

#[derive(Clone, Copy)]
enum Slot {
    /// by a binder of the proof
    Bound,
    /// it stands for this term
    For(Tm),
}

/// What tells the type of a loose term, so that a `let` may bind it.
#[derive(Clone, Copy)]
enum Typed {
    Proof(P),
    Term(N),
    Of(Val),
    /// a text that tells its type, in its environment
    In(Scope, Tm),
    /// a type in the universe of this one
    Beside(Val),
    /// the type itself, as a loose term
    Written(Tm),
}

struct Writer<'w, 'c, 'a, 'h> {
    s: &'w mut Search<'c, 'a, 'h>,
    /// the depth of the call's context
    base: u32,
    slots: Vec<(Slot, Name)>,
    slot_of: Map<V, Tm>,
    /// how often each row is named
    uses: Map<P, u32>,
    /// congruences as they are written, and those that are written out wherever they stand
    parted: Map<P, Pf>,
    always: Set<P>,
    rows: Map<P, Tm>,
    values: Map<(Val, Val), Tm>,
    renamings: Map<Vec<V>, (Ren, Scope)>,
    texts: Map<(Tm, Scope, Val), Tm>,
    /// the variable for each part of a line, by its place; how a line is written, by its end and the parts that move; its text, with
    /// `binds_over_a_variable`
    holes: Map<(N, usize), Val>,
    lines: Map<(Val, N, Vec<(N, Val, N)>), Val>,
    texts_of_lines: Map<(Val, usize), (Tm, bool)>,
    /// long applications, by the terms for the variables that they name
    loose_calls: Map<(Tm, u32, Vec<Tm>), Tm>,
    /// 0, 1, the faces at which the innermost dimension is one of these, and the first slot
    often: [Tm; 5],
    /// paths that are applied at a dimension
    applied: Set<Tm>,
    in_values: Set<Tm>,
    /// eliminators at closed methods
    functions: Map<(Val, Tm, (u32, usize)), Tm>,
    typed: Map<Tm, Typed>,
    /// for each body marked `HERE`: its number, and what tells its type
    goals: Map<Tm, (usize, Typed)>,
    free: place::Free,
}

fn untold() -> Stop {
    Stop::Outside(Outside::TypeNotTold)
}

impl Search<'_, '_, '_> {
    /// The proof of the call's goal, as a term of its context.
    pub fn written(&mut self, p: P) -> Try<Tm> {
        // (a match that a call has left is written as the call)
        let outer = std::mem::take(&mut self.tc.m.leaves_matches);
        let done = self.written_so(p);
        self.tc.m.leaves_matches = outer;
        done
    }

    fn written_so(&mut self, p: P) -> Try<Tm> {
        let (base, goal) = (self.call.cx.depth, self.call.goal);
        let [zero, one, i, first] =
            [Node::Zero, Node::One, Node::Var(0), Node::Var(base + 1)].map(|it| self.tc.mk(it));
        let often = [
            zero,
            one,
            self.tc.mk(Node::Eq(i, zero)),
            self.tc.mk(Node::Eq(i, one)),
            first,
        ];
        let slots = vec![(Slot::Bound, Name(0)); 1 + self.proofs.vars.len()];
        let mut w = and_defaults! {
            Writer { s: self, base, slots, often, }
            slot_of uses parted always rows values renamings texts holes lines
            texts_of_lines loose_calls applied in_values functions typed goals free
        };
        w.count(p);
        let loose = w.row(p)?;
        let loose = w.here(loose, Typed::Of(goal));
        w.placed(loose)
    }
}

impl Pf {
    /// The rows that it names.
    pub fn rows(&self) -> Vec<P> {
        match self {
            Pf::Term(_) | Pf::Val(..) | Pf::Tm(_) | Pf::Refl(_) | Pf::Same(..) => Vec::new(),
            Pf::App(f, all) => [&[*f], &all[..]].concat(),
            Pf::Rec(_, all)
            | Pf::Con(_, all)
            | Pf::Trans(all)
            | Pf::Refuted(_, all)
            | Pf::Line(.., all) => all.to_vec(),
            Pf::Proj(p, _) | Pf::Lam(.., p) | Pf::At(p, ..) | Pf::Sym(p) => vec![*p],
            Pf::Field(p, _) | Pf::Apart(p) | Pf::Absurd(p, ..) => vec![*p],
            Pf::Along(_, all, _) => all.iter().map(|it| it.1).collect(),
            Pf::Moved(p, q) => vec![*p, *q],
            Pf::Cases(it) => it.each.iter().map(|it| it.body).chain([it.on]).collect(),
        }
    }
}

impl Writer<'_, '_, '_, '_> {
    fn count(&mut self, first: P) {
        let mut todo = vec![first];
        while let Some(p) = todo.pop() {
            let uses = self.uses.entry(p).or_default();
            *uses += 1;
            if *uses > 1 && !self.always.contains(&p) {
                // (each use of a path that is turned, or noted with other ends, is a use of the path itself)
                if let Pf::At(q, ..) | Pf::Sym(q) = self.is(p) {
                    todo.push(q);
                }
                continue;
            } else if !self.parted.contains_key(&p) {
                self.part_out(p);
            }
            todo.extend(self.is(p).rows());
            self.s.toil(1);
        }
    }

    fn mk(&mut self, node: Node) -> Tm {
        self.s.toil(1);
        self.s.tc.mk(node)
    }

    fn node(&self, t: Tm) -> Node<'_> {
        self.s.tc.m.terms.node(t)
    }

    /// The slot of this index, if it is one. The first is bound by nothing; the search's variables follow, in their order.
    fn slot(&self, ix: u32) -> Option<u32> {
        ix.checked_sub(self.base + 1)
    }

    fn a_slot(&mut self, is: Slot, name: Name) -> Tm {
        self.slots.push((is, name));
        self.s.tc.m.out().var(self.base + self.slots.len() as u32)
    }

    fn a_dimension(&mut self) -> Tm {
        let i = self.s.tc.m.name("i");
        self.a_slot(Slot::Bound, i)
    }

    fn under(&mut self, slot: Option<Tm>, body: Tm) -> Tm {
        let slot = slot.unwrap_or(self.often[4]);
        self.mk(Node::Prim(UNDER, &[slot, body]))
    }

    fn lam(&mut self, slot: Option<Tm>, body: Tm) -> Tm {
        let body = self.under(slot, body);
        self.mk(Node::Lam(Binder::Term, body))
    }

    fn arrow(&mut self, dom: Tm, cod: Tm) -> Tm {
        let cod = self.under(None, cod);
        self.mk(Node::Pi(dom, cod))
    }

    fn app(&mut self, f: Tm, args: &[Tm]) -> Tm {
        self.s.toil(1);
        self.s.tc.app(f, args)
    }

    fn variable(&mut self, x: V) -> Try<Tm> {
        Ok(kept!(self.slot_of, x, {
            let it = self.s.proofs.var(x);
            let (ty, name) = (it.ty, it.name);
            let is = match it.is {
                Bound::Binder => Slot::Bound,
                Bound::For(p) => {
                    self.count(p);
                    let t = self.row(p)?;
                    Slot::For(self.stated(t, Typed::Of(ty))?)
                }
            };
            self.slots[1 + x.0 as usize] = (is, name);
            self.s.tc.m.out().var(self.base + 2 + x.0)
        }))
    }

    /// A value of type `ty`, or one that tells its type.
    fn value(&mut self, v: Val, ty: Val) -> Try<Tm> {
        Ok(kept!(self.values, (v, ty), {
            let mut named = self.s.bound_in(v);
            if ty != Val::NONE {
                named.extend(self.s.bound_in(ty));
            }
            named.sort_unstable();
            named.dedup();
            let slots = (named.iter().map(|&x| self.variable(x))).collect::<Try<Vec<_>>>()?;
            let (call, m, vars) = (self.s.call.cx, &mut *self.s.tc.m, &self.s.proofs);
            let (by, at) = self.renamings.entry(named.clone()).or_insert_with(|| {
                let vars = || named.iter().map(|&x| vars.var(x));
                let src = vars().fold(call.depth, |src, it| src.max(it.level + 1));
                let stamp = if named.is_empty() { 0 } else { m.stamp() };
                let dst = call.depth + named.len() as u32;
                let mut by = Ren {
                    src,
                    dst,
                    stamp,
                    ..Ren::own(call)
                };
                (vars().zip(call.depth..)).for_each(|(it, to)| _ = m.send(&mut by, it.val, to));
                (by, m.push_all(call.env, vars().map(|it| it.val)))
            });
            let (t, at) = (m.read_at(by, v, ty, by.src).map_err(|_| untold())?, *at);
            let t = self.unrooted(t);
            let t = self.text(t, ty, (at, &slots))?;
            self.stands_in_a_value(t);
            t
        }))
    }

    /// A text as a loose term. Its heavy parts, unless closed, are noted with their types, so that they may be bound.
    fn text(&mut self, t: Tm, ty: Val, (at, with): (Scope, &[Tm])) -> Try<Tm> {
        self.s.probe();
        let terms = self.s.tc.m.terms;
        if let Node::Ext(1, of, &[[zero, from], [one, to]]) = terms.node(t)
            && [zero, one] == self.often[2..4]
            && terms.weight(t) >= HEAVY
            && !terms.hole(t)
            && [of, from, to].iter().all(|&it| !terms.mentions(it, 0, 1))
        {
            let out = |it| (self.s.tc.m).substitute(it, &|m, ix| m.out().var(ix - 1));
            let [of, from, to] = [of, from, to].map(out);
            let ty = self.s.tc.m.eval_in(at, of);
            let one = |(it, ty)| self.text(it, ty, (at, with));
            let [of, from, to] = [(of, Val::NONE), (from, ty), (to, ty)].map(one);
            return Ok(self.path_type(of?, from?, to?));
        }
        let goes_in = match terms.node(t) {
            Node::App(..) | Node::Proj(..) => terms.cases(t).is_none(),
            Node::Con(..) | Node::Rec(..) => ty != Val::NONE,
            _ => false,
        };
        if terms.weight(t) < HEAVY || !goes_in || terms.hole(t) || terms.loose(t) == 0 {
            return Ok(self.loosened(t, with));
        }
        let ty = if self.s.tc.m.infers(t) { Val::NONE } else { ty };
        Ok(kept!(self.texts, (t, at, ty), {
            self.s.tc.m.meter.enters();
            let one = |(k, &c)| {
                let asks = matches!(terms.node(c), Node::Con(..) | Node::Rec(..))
                    && terms.weight(c) >= HEAVY;
                let of = match asks {
                    true => self.type_of_child(t, k, ty, at),
                    false => Val::NONE,
                };
                self.text(c, of, (at, with))
            };
            let kids = (terms.children(t).iter().enumerate().map(one)).collect::<Try<Vec<_>>>();
            self.s.tc.m.meter.leaves();
            self.s.toil(1);
            let mut it = self.s.tc.m.out().remake(t, &kids?);
            if ty == Val::NONE {
                self.typed.entry(it).or_insert(Typed::In(at, t));
            } else if let Some(of) = self.short_type(ty) {
                it = self.marked(AS, &[of, it]);
            }
            it
        }))
    }

    /// A type as a term, unless writing it takes long: a part with no type in hand stays where it stands.
    fn short_type(&mut self, ty: Val) -> Option<Tm> {
        let met = self.s.tc.met_a_bound;
        let it = within(self, |w| w.s.tc, A_TYPE, |w| w.value(ty, Val::NONE).ok());
        self.s.tc.met_a_bound = met;
        it?
    }

    /// The type at which child `k` of the text stands. `ty` is that of the text, if it does not tell it.
    fn type_of_child(&mut self, t: Tm, k: usize, ty: Val, at: Scope) -> Val {
        let m = &mut *self.s.tc.m;
        let (whole, ty, all) = (m.eval_in(at, t), m.force(ty), m.terms.children(t));
        // (the text may have computed, if its head is a `let`)
        let (Node::App(f, _), view) = (m.node(t), m.view(whole)) else {
            let built = matches!(m.node(t), Node::Con(..) | Node::Rec(..));
            return (self.s).type_of_field(if built { ty } else { Val::NONE }, whole, k);
        };
        let same = match (m.node(f), view) {
            (Node::Def(d, _), View::Call(e, ..) | View::Rigid(e, ..)) => d == e,
            (Node::Data(..), View::Data(..)) | (Node::Record(..), View::Record(..)) => true,
            (_, View::App(g, _)) => m.eval_in(at, f) == g,
            _ => false,
        };
        let (f, args) = if same {
            m.function(whole)
        } else {
            return Val::NONE;
        };
        match args.len() + 1 == all.len() && k > 0 {
            true => m.along(f, args.to(k - 1), true),
            false => Val::NONE,
        }
    }

    /// A term of the call's context and so many more variables, with these terms for them.
    fn loosened(&mut self, t: Tm, with: &[Tm]) -> Tm {
        self.s.probe();
        let (n, terms) = (with.len() as u32, self.s.tc.m.terms);
        let long = terms.weight(t) == u8::MAX && !terms.hole(t);
        let (Some((f, args)), true) = (terms.app(t), long && n > 0) else {
            return match n {
                0 => t,
                _ => (self.s.tc.m).substitute(t, &|m, ix| match ix.checked_sub(n) {
                    Some(outer) => m.out().var(outer),
                    None => with[(n - 1 - ix) as usize],
                }),
            };
        };
        // (the cases of a long match are the same in many lines, of which each has another subject)
        self.s.owes(u64::from(n) / 16);
        let mask = terms.mask(t);
        let named = (with.iter().rev().zip(0..)).filter(|it| mask >> it.1.min(63) & 1 == 1);
        let key = (t, n, Vec::from_iter(named.map(|it| *it.0)));
        kept!(self.loose_calls, key, {
            let head = self.loosened(f, with);
            let args = Vec::from_iter(args.iter().map(|&x| self.loosened(x, with)));
            let it = self.app(head, &args);
            if let Some(ty) = self.type_of_cases(t, &args, with) {
                self.typed.entry(it).or_insert(Typed::Written(ty));
            }
