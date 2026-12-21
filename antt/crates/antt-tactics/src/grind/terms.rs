// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Values as terms: a graph with one node for each head over given parts. How a value is read does not depend on the case, so the
//! table lasts for the search. A lemma's keys are terms too, with *holes* for its variables.

use super::Search;
use super::code::Codes;
use super::proof::{Needs, V};
use super::sets::Sets;
use super::trail::kept;
use crate::int::Int;
use crate::omega::kit::{K, Numerals};
use crate::tc::RIGID;
use antt_values::globals::Data;
use antt_values::{
    ConId, Cx, DataId, DefId, FIELDS, FIRST_BLANK, Kind, Labels, Lenv, Level, Levels, Map, Name,
    Node as Tn, RecId, Scope, Set, Tag, Tm, Val, View,
};
use std::hash::{Hash, Hasher};
use std::rc::Rc;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug, Default)]
pub struct N(pub u32);

/// What a term is at its top, with its parts.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Head {
    /// by level and binder
    Var(u32, u32),
    /// a lemma's variable, by its level from `RIGID` on
    Hole(u32),
    /// a definition that does not unfold, or an axiom, with no argument
    Const(DefId, Levels),
    /// [function, argument]
    App,
    /// a native operation at all its arguments, stuck: [arguments…]
    Op(DefId),
    /// by its place among the numerals
    Num(u32),
    /// [number]
    Suc,
    /// a character or a text
    Lit(Tm),
    /// [fields…], and last the type if the constructor does not tell it ([`Search::typed`])
    Con(ConId),
    /// [fields…, type]
    Rec(Labels),
    /// [record]
    Proj(Name),
    /// [parameters…, indices…]
    Data(DataId, u32, Levels),
    /// [parameters…]
    Record(RecId, Levels),
    /// over a constant line: [type, start, end]
    Path,
    Type(Level),
    /// a stuck match of this sort: [subject, cases, indices…]
    Elim(u32),
    /// A text with a free variable for each part that names none of its binders (code.rs): [parts…], and last the type of a λ.
    Code(Code, Tm),
    /// Any other value, as a text over its variables, so that it meets only what is written alike: [variables…], and last its type
    /// unless it tells that. A type former that lacks arguments is a text over those that it has.
    Unknown(Tm),
    /// a value that has not been read, since it stands far down or is slow: [type]
    Unread(Val),
    /// in place of a type that nothing tells
    Untold,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Code {
    Lam,
    /// its first part is the domain
    Pi,
    RecTy,
    /// the parameters, motives and methods of an eliminator
    Cases,
}

pub struct Node {
    pub head: Head,
    kids: (u32, u32),
    /// The value in head form. It and `shown` name no variable that the parts do not name.
    pub val: Val,
    /// the value as it was first met, with calls folded
    pub shown: Val,
    /// `NONE` until it is asked for; `DEAD` if it cannot be told
    ty: Val,
    pub height: u32,
    /// the same, where a field of a variable counts as a variable
    pub built: u32,
    /// how many instances of lemmas and cases led to it
    pub chain: u8,
    /// the goal, an entry or a hypothesis names it
    pub of_the_text: bool,
    /// a lemma's variable or level stands in it
    pub holes: bool,
    pub needs: Needs,
    names: Names,
    /// the node made before it with the same hash, plus one; 0 if there is none
    next: u32,
    /// for a function: whether its result type names its argument, once that is asked
    depends: Option<bool>,
}

/// What new terms are marked with.
#[derive(Clone, Copy, Default)]
pub struct Brought {
    pub chain: u8,
    pub by_the_text: bool,
    /// a term that is no taller adds no link to the chain
    pub tall: u32,
}

/// The variables beyond the call's context that something names: the number of a set (sets.rs). 0 is the empty one.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Default)]
pub(super) struct Names(u32);

/// In a set of names, a variable of the search is its number, a hole is its level, and any other is this plus its binder.
const STRAY: u32 = 1 << 29;

#[derive(Default)]
pub struct Terms {
    nodes: Vec<Node>,
    kids: Vec<N>,
    by_hash: Map<u64, N>,
    numerals: Vec<Int>,
    numeral_at: Map<Int, u32>,
    /// the terms of values that tell their type, and of unread values
    pub(super) read: Map<Val, N>,
    pub(super) unread: Map<Val, N>,
    /// whether a λ was read as the function that it applies, and whether a lemma holds a λ
    pub(super) functions: [bool; 2],
    /// the unread terms in the order in which they were met; the terms of values with the type at which they were read
    pub(super) left: Vec<N>,
    pub(super) read_typed: Map<(Val, Val), N>,
    /// the type at which a value that does not tell its type was first read
    pub(super) type_met: Map<Val, Val>,
    /// terms that take long to compute
    pub slow: Set<N>,
    /// for a λ with calls among its parts: the call that computed to it, while it is read; then its closures, with those calls
    pub(super) left_by: Map<Val, Val>,
    pub(super) closures: Map<N, Vec<(Val, Val)>>,
    pub(super) cases: Map<(Val, u32), N>,
    /// for a stuck value that is applied, projected or matched: how it stood before it was computed
    pub(super) folded: Map<Val, Val>,
    /// the calls of definitions that have computed to a term
    pub(super) calls: Map<N, Vec<Val>>,
    /// for a type all of whose elements convert, the term that stands for them; for that term, itself
    pub(super) proofs: Map<N, N>,
    /// an unread value and what it was read as, both ways
    pub(super) twins: Map<N, N>,
    pub(super) codes: Codes,
    pub sets: Sets,
    /// the places that each of these sets needs
    needed: Vec<Needs>,
    names_in: Map<Val, Names>,
    compare: Option<DefId>,
    leaned_on: Map<(Head, usize), Rc<[bool]>>,
    /// whether a lemma's level stands in the text
    patterned: Map<Tm, bool>,
    /// the terms that count toward the limit
    pub counted: u64,
    pub brought: Brought,
}

impl Terms {
    /// An estimate of what its tables hold.
    pub fn bytes(&self) -> usize {
        let by_value = self.read.len() + self.read_typed.len() + self.names_in.len();
        self.nodes.len() * 160 + self.kids.len() * 4 + by_value * 32 + self.sets.bytes()
    }

    pub fn len(&self) -> usize {
        self.nodes.len()
    }
}

/// A term costs more steps once there are so many: in `grind`, and in `grind_qf`.
const MANY: [u64; 2] = [60_000, 30_000];

impl<'h> Search<'_, '_, 'h> {
    pub fn view(&self, v: Val) -> View<'h> {
        self.tc.m.view(v)
    }

    pub fn force(&mut self, v: Val) -> Val {
        self.tc.m.force(v)
    }

    /// The declaration and the sort of a data type in head form.
    pub fn data_of(&self, ty: Val) -> Option<(&'h Data, u32)> {
        match self.view(ty) {
            View::Data(d, sort, ..) => Some((self.tc.m.data(d), sort)),
            _ => None,
        }
    }

    /// The constructors with no field, if the type is data with no index and no path.
    pub fn constants_of(&mut self, ty: Val) -> Vec<Val> {
        let plain = self.data_of(ty).filter(|it| it.0.info().plain);
        let all = plain.iter().flat_map(|(data, sort)| {
            let own = (data.first_con.0..).zip(&data.cons);
            own.filter(move |it| it.1.sort == *sort && it.1.fields.is_empty())
        });
        (all.map(|it| self.tc.m.con_value(ConId(it.0), &[]))).collect()
    }

    /// `ty` is in head form.
    pub fn is_a_record(&self, ty: Val) -> bool {
        matches!(self.view(ty), View::Record(..) | View::RecTy(..))
    }

    pub fn shown(&self, n: N) -> Val {
        self.node(n).shown
    }

    /// The parts of two terms, place by place.
    pub fn side_by_side(&self, a: N, b: N) -> Vec<(N, N)> {
        Vec::from_iter((self.kids(a).iter().copied()).zip(self.kids(b).iter().copied()))
    }

    #[inline]
    pub fn node(&self, n: N) -> &Node {
        self.looks();
        &self.terms.nodes[n.0 as usize]
    }

    pub fn head(&self, n: N) -> Head {
        self.node(n).head
    }

    pub fn kids(&self, n: N) -> &[N] {
        let (from, len) = self.node(n).kids;
        &self.terms.kids[from as usize..][..len as usize]
    }

    pub fn kid(&self, n: N, k: usize) -> N {
        self.kids(n)[k]
    }

    pub fn needs(&self, n: N) -> Needs {
        self.node(n).needs
    }

    /// The node of this head over these parts. `val` is a head form of it, and `shown` that with calls folded.
    pub(super) fn node_of(&mut self, head: Head, kids: &[N], [val, shown]: [Val; 2], ty: Val) -> N {
        let mut h = antt_values::hash::Words::default();
        (head, kids).hash(&mut h);
        let (hash, text) = (h.finish(), self.terms.brought.by_the_text);
        let first = self.terms.by_hash.get(&hash).map_or(0, |n| n.0 + 1);
        let mut at = first;
        while let Some(n) = at.checked_sub(1).map(N) {
            // (which nodes share a hash depends on how a run numbers its items, so only the node that is found is paid for)
            let it = &self.terms.nodes[n.0 as usize];
            if it.head == head && self.kids(n) == kids {
                self.terms.nodes[n.0 as usize].of_the_text |= text;
                return n;
            }
            at = it.next;
        }
        let own = match head {
            Head::Var(..) | Head::Hole(_) | Head::Unread(_) => self.names_of(val),
            _ => Names(0),
        };
        let names = (kids.iter()).fold(own, |all, &k| self.union(all, self.node(k).names));
        let val = match self.names_no_more(val, names) {
            true => val,
            false => {
                let parts = Vec::from_iter(kids.iter().map(|&k| self.shown(k)));
                let it = self.over(head, val, kids, &parts);
                self.force(it)
            }
        };
        let shown = match shown == val || self.names_no_more(shown, names) {
            true => shown,
            false => val,
        };
        let ty = ty.some().filter(|&it| self.names_no_more(it, names));
        let (ty, below) = (
            ty.unwrap_or(Val::NONE),
            kids.iter().map(|&k| self.node(k).height + 1).max(),
        );
        let height = match head {
            Head::App => (self.node(kids[0]).height).max(self.node(kids[1]).height + 1),
            _ => below.unwrap_or(0),
        };
        let below = kids.iter().map(|&k| self.node(k).built + 1).max();
        let built = match head {
            Head::App => (self.node(kids[0]).built).max(self.node(kids[1]).built + 1),
            Head::Proj(_) if below == Some(1) => 0,
            _ => below.unwrap_or(0),
        };
        let holes = (self.terms.sets.cell(names.0)).is_some_and(|it| it.0 >= RIGID)
            || kids.iter().any(|&k| self.node(k).holes)
            || self.has_a_pattern_level(head);
        let Brought { chain, tall, .. } = self.terms.brought;
        self.pay_for(head, holes);
        let n = N(self.terms.nodes.len() as u32);
        let from = self.terms.kids.len() as u32;
        let needs = self.needed_for(names);
        self.terms.kids.extend(kids);
        self.terms.nodes.push(Node {
            head,
            kids: (from, kids.len() as u32),
            val,
            shown,
            ty,
            height,
            built,
            chain: chain.saturating_sub(u8::from(if tall > 0 {
                built <= tall
            } else {
                height == 0
            })),
            of_the_text: text,
            holes,
            needs,
            names,
            next: first,
            depends: None,
        });
        self.terms.by_hash.insert(hash, n);
        n
    }

    fn pay_for(&mut self, head: Head, holes: bool) {
        let counts = !(holes || matches!(head, Head::Code(Code::Cases, _)));
        self.terms.counted += u64::from(counts);
        let many = self.terms.counted > MANY[usize::from(self.ground)];
        self.toil(if many { 96 } else { 8 });
    }

    fn has_a_pattern_level(&mut self, head: Head) -> bool {
        let (terms, first) = (self.tc.m.terms, self.tc.first_pattern);
        let open =
            |l: &Level| (terms.level_pairs(*l)).any(|it| (first..FIRST_BLANK).contains(&it.0));
        match head {
            Head::Const(_, ls) | Head::Data(_, _, ls) | Head::Record(_, ls) => {
                terms.levels(ls).iter().any(open)
            }
            Head::Type(l) => open(&l),
            Head::Code(_, t) | Head::Unknown(t) if terms.flags(t) & antt_values::LEVEL != 0 => {
                let holds = |it: Tn| match it {
                    Tn::Type(l) => open(&l),
                    Tn::Def(_, ls) | Tn::Record(_, ls) | Tn::PathCon(_, ls) => {
                        terms.levels(ls).iter().any(open)
                    }
                    Tn::Data(_, _, ls) | Tn::Elim(_, _, ls, ..) => {
                        terms.levels(ls).iter().any(open)
                    }
                    _ => false,
                };
                kept!(self.terms.patterned, t, {
                    antt_values::data::any_node(terms, t, &mut Default::default(), holds)
                })
            }
            _ => false,
        }
    }

    /// Its type; `NONE` if that cannot be worked out.
    pub fn type_of(&mut self, n: N) -> Val {
        if self.node(n).ty == Val::NONE {
            let ty = self.type_anew(n);
            self.terms.nodes[n.0 as usize].ty = ty.some().unwrap_or(Val::DEAD);
        }
        (Some(self.node(n).ty).filter(|&it| it != Val::DEAD)).unwrap_or(Val::NONE)
    }

    fn type_anew(&mut self, n: N) -> Val {
        let val = self.node(n).val;
        match self.head(n) {
            Head::Num(_) | Head::Suc => self.kit.numbers,
            Head::Con(c) if !self.typed(c) => {
                let (d, sort) = (self.tc.m.con_ref(c).data, self.tc.m.con_of(c).2.sort);
                (self.tc.m).data_value(d, sort, Lenv::new(Levels::NONE, self.cx.held()), &[])
            }
            Head::Code(Code::Cases, _) => self.type_of_function(val),
            Head::Untold => Val::NONE,
            _ if self.fields(n).len() < self.kids(n).len() => {
                let ty = self.kids(n)[self.kids(n).len() - 1];
                self.shown(ty)
            }
            _ if val.neutral() => self.tc.m.type_of(val),
            _ if val.tag() == Tag::Lam => self.type_of_function(val),
            Head::Lit(t) => self.tc.infer(self.call.cx, t).unwrap_or(Val::NONE),
            Head::Var(..) => Val::NONE,
            _ => self.universe_of(val),
        }
    }

    pub(super) fn universe_of(&mut self, ty: Val) -> Val {
        match self.tc.m.sort_of(self.cx.depth, ty) {
            antt_values::Sort::Kan(l) => self.tc.m.universe_at(l),
            _ => Val::NONE,
        }
    }

    /// The head form of its type.
    pub fn type_head(&mut self, n: N) -> Val {
        let ty = self.type_of(n);
        let mut head = self.force(ty);
        // A declared field's type may name a definition that is sealed where it is declared and unfolds here.
        while let View::Rigid(d, lv, args) = self.view(head)
            && lv.held() != self.cx.held()
        {
            let here = Lenv::new(lv.levels(), self.cx.held());
            let again = self.tc.m.call_value(d, here, &args.to_vec());
            if std::mem::replace(&mut head, self.force(again)) == head {
                break;
            }
        }
        head
    }

    pub fn is_a_number(&mut self, n: N) -> bool {
        match self.head(n) {
            Head::Num(_) | Head::Suc => true,
            Head::Op(d) if self.kit.operation(d).is_some() => true,
            Head::Var(..) | Head::Hole(_) | Head::Const(..) | Head::App | Head::Op(_) => {
                self.has_numbers(n)
            }
            Head::Proj(_) | Head::Elim(_) | Head::Unknown(_) | Head::Unread(_) => {
                self.has_numbers(n)
            }
            _ => false,
        }
    }

    fn has_numbers(&mut self, n: N) -> bool {
        let ty = self.type_head(n);
        matches!(self.view(ty), View::Data(d, ..) if d == self.kit.nat.0)
    }

    pub fn numeral(&self, n: N) -> Option<&Int> {
        match self.head(n) {
            Head::Num(k) => Some(&self.terms.numerals[k as usize]),
            _ => None,
        }
    }

    pub fn numeral_term(&mut self, n: &Int) -> N {
        let v = self.tc.numeral_value(n);
        let next = self.terms.numerals.len() as u32;
        let k = *self.terms.numeral_at.entry(n.clone()).or_insert(next);
        if k == next {
            self.terms.numerals.push(n.clone());
        }
        self.node_of(Head::Num(k), &[], [v, v], self.kit.numbers)
    }

    /// The member of `arith` that a native operation is.
    pub fn operation(&self, n: N) -> Option<K> {
        match self.head(n) {
            Head::Op(d) => self.kit.operation(d),
            _ => None,
        }
    }

    fn called(&mut self, d: DefId, args: &[N]) -> N {
        let args = Vec::from_iter(args.iter().map(|&x| self.shown(x)));
        let lv = Lenv::new(Levels::NONE, self.cx.held());
        let v = self.tc.m.call_value(d, lv, &args);
        self.read(v, Val::NONE)
    }

    /// That operation at these numbers, computed as far as it goes.
    pub fn operate(&mut self, op: K, args: &[N]) -> N {
        self.called(self.kit.def(op), args)
    }

    pub fn suc(&mut self, n: N) -> N {
        let v = self.tc.m.con_value(self.kit.suc, &[self.shown(n)]);
        self.read(v, Val::NONE)
    }

    pub fn comparison(&mut self) -> DefId {
        *self.terms.compare.get_or_insert_with(|| {
            // The name is taken from the type of a member: (a b : ℕ) → Path Ordering (compare a b) lt → a < b
            let (m, mut ty) = (&mut *self.tc.m, Tm(0));
            let mut rest = m.type_text(self.kit.def(K::CompareLt));
            for _ in 0..3 {
                let Tn::Pi(a, b) = m.node(rest) else {
                    unreachable!("the type of compare-lt")
                };
                (ty, rest) = (a, b);
