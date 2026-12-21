








































                                    self.states(it, depth + 1) || self.holds_nothing(it, HOLLOW)
                                || (self.each_entry(head, c).into_iter()).any(|it| {
                                })
                            self.ground
                        && (0..data.cons.len() as u32).all(|c| {
                        && data.info().cons.iter().all(flat)
                        .all(|&part| self.states(self.ty(part), 1));
                        .iter()
                        .parts(it)
                        Says::Implies(self.stated(dom), self.stated(end))
                        })
                    !c.recs.is_empty() && c.recs.iter().all(Option::is_none)
                    !self.tc.m.terms.mentions(t, 0, k as u32) && !self.tc.m.terms.rooted(t)
                    && self
                    (false, _) => Says::Opaque,
                    (true, true) => Says::Empty,
                    _ => Says::Data,
                    _ if self.states(head, 0) => Says::Sum,
                    end.map_or(Says::ForAll, |end| {
                    false => Says::Record,
                    let end = self.end_that_drops_it(head, dom);
                    let end = self.tc.m.pi_cod(head, Val::STAR);
                    let n = self.type_term(it);
                    Says::Implies(self.stated(dom), self.stated(end))
                    self.see(a);
                    self.see(b);
                    self.see(n);
                    true => Says::Each,
                    || data.cons.is_empty()
                    || data.sorts.len() == 1
                    })
                !data.info().plain
                (!info.dependent.contains(&true)).then_some(())?;
                (laws && self.holds_a_function(it)).then_some(Predicate::OfStatements)
                (same.or_broken(&self.broken)?).then_some(())?;
                .all(|it| self.holds_nothing(it, deep - 1))
                _ => self.equation(a, b),
                _ => {}
                _ => {}
                _ if self.names_what_they_name(self.ty(it), [a, b]) => it,
                _ if self.type_of(a) == Val::NONE => it,
                Count::Depth
                Count::Types
                let [a, b] = [0, 1].map(|k| self.read(args.get(k), self.kit.numbers));
                let all = self.each_entry(head, c);
                let apart = |(k, &t)| {
                let data = self.tc.m.data(d);
                let data = self.tc.m.data(d);
                let each = |s: &mut Self| Rc::from_iter(all.into_iter().map(|ty| s.stated(ty)));
                let end = self.end_at_a_variable(head, dom);
                let fields = self.tc.m.tele(head, FIELDS);
                let flat = |c: &antt_values::data::ConInfo| {
                let laws = says == Says::Each
                let same = self.tc.a_look(A_LOOK, |tc| tc.m.conv_ty(depth, line, ty));
                match (data.info().plain, data.cons.is_empty()) {
                match fields.iter().enumerate().all(apart) && !self.has_a_private_field(head) {
                None => Says::Cube,
                None => Says::Cube,
                None if self.tc.ends(head).is_some() => Says::Opaque,
                Rc::from_iter(all.into_iter().map(|ty| s.stated(ty)))
                records.push(its);
                return true;
                Says::Le(..) => self.order(a, b),
                Says::Le(a, b)
                Says::Le(a, b) | Says::Eq(a, b) => {
                Says::Opaque => {
                self.states(end, depth + 1) || self.ground && self.holds_nothing(end, HOLLOW)
                self.tc.rigid(ty).1
                self.tc.rigid(types[k]).1
                Some((dom, _)) => {
                Some((dom, _)) if self.tc.mentions_its_variable(head) => {
                Some([ty, a, b]) => Says::Eq(self.read(a, ty), self.read(b, ty)),
                Some(Predicate::OfFunctions)
                Some(self.as_brought(it, each))
                todo.extend(inner.into_iter().rev().map(|it| (it, depth + 1)));
                unreachable!("a sum")
                Val::STAR
                Val::STAR
                View::Pi(..) => return true,
                View::Record(..) | View::RecTy(..) => todo.extend(self.each_entry(head, FIELDS)),
                }
                }
                }
                }
                }
                }
                };
                };
            && (self.each_entry(head, FIELDS).into_iter())
            && self.is_a_record(head)
            (head, says)
            (s.tc.m).eval_with(Scope::empty(Lenv::NONE), &[s.ty(it)], text)
            .then_some(())?;
            // (it may be spelled with a variable that it drops, and that another case does not have)
            16 * DEEP
            > self.most(TYPES * 10).min(TYPES).max(self.most(0))
            _ => head.neutral(),
            _ => Says::Cube,
            _ => self.states(self.ty(it), 0),
            _ => Vec::new(),
            _ if head.neutral() => Says::Opaque,
            all.all.push((ty, None));
            all.brought.push(self.terms.brought);
            at.push(if named {
            at.push(if named {
            DEEP
            false => Ok(is),
            false => Val::STAR,
            if !fields.is_empty() && fields.iter().all(written) && self.states(head, 0) {
            if !self.is_far_inside(depth + 1) {
            if line.flags() & atom_bit(i) != 0 {
            if self.is_a_record(its) {
            it
            left -= 1;
            left -= 1;
            let [family, from, to] = [3, 1, 0].map(|x| s.tc.m.out().var(x));
            let all = self.each_entry(head, FIELDS);
            let at = m.raw([Val::dim(i)]);
            let cons = &self.tc.m.data(d).info().cons;
            let fields = &self.tc.m.record(r).fields;
            let head = self.force(ty);
            let head = self.force(ty);
            let head = self.former(it);
            let head = self.former(it);
            let i = m.fresh(head.flags());
            let inner = self.inner(it);
            let it = self.stated(ty);
            let its = self.force(ty);
            let line = m.family(head, at);
            let line = m.open(line);
            let lv = Lenv::new(Levels::NONE, s.cx.held());
            let n = self.type_term(it);
            let parts = [s.type_of(a), s.shown(a), s.shown(b)];
            let says = self.as_brought(it, |s| s.said_by(head));
            let side = |(c, info): (u32, &antt_values::data::ConInfo)| {
            let sides = [a, b].map(|n| s.shown(n));
            let text = s.tc.m.out().pi(Name(0), x, s.kit.bottom.1);
            let text = s.tc.path_type(family, from, to);
            let ty = self.tc.m.entry_type(head, FIELDS, k, |_, j| at[j]);
            let ty = ty(self);
            let View::Data(d, ..) = self.view(head) else {
            let written = |&t| matches!(self.tc.m.node(t), antt_values::Node::Pi(..));
            let x = s.tc.m.out().var(0);
            match says {
            match self.says(it) {
            match self.view(head) {
            Rc::from_iter((0..).zip(cons).map(side))
            return false;
            return false;
            return it;
            return known;
            return None;
            return None;
            return None;
            s.tc.m.data_value(s.kit.le.0, 0, lv, &sides)
            s.tc.m.eval_with(Scope::empty(Lenv::NONE), &parts, text)
            Says::Each => self.parts(it).to_vec(),
            Says::Implies(premise, end) => vec![premise, end],
            Says::Sum => Vec::from_iter(self.sides(it).iter().flatten().flat_map(|it| it.to_vec())),
            self.as_brought(it, |s| s.read(s.ty(it), Val::NONE))
            self.as_brought(it, |s| {
            self.met.unread = Some(if depth > deep {
            self.see(n);
            self.see_the_name(it);
            self.statements.all[it.0 as usize].1 = Some((head, says));
            self.statements.all[it.0 as usize].1 = Some((ty, says));
            self.toil(1);
            Some((_, Says::Data)) => false,
            Some((_, Says::Le(..) | Says::Eq(..) | Says::Empty | Says::Sum | Says::Opaque)) => true,
            St(all.all.len() as u32 - 1)
            true => Err(Stop::Count(Count::Types)),
            true => self.tc.rigid(dom).1,
            types.push(self.tc.m.entry_type(ty, which, k, |_, j| at[j]));
            View::Data(d, ..) => {
            View::Data(d, ..) => {
            View::Data(d, _, _, args) if d == self.kit.le.0 => {
            View::Ext(..) => match self.path_of(head) {
            View::Ext(..) => self.tc.ends(head).is_some(),
            View::Pi(..) => match self.tc.term_pi(head) {
            View::Pi(..) => self.tc.term_pi(head).is_some_and(|(dom, _)| {
            View::Record(..) | View::RecTy(..) => self.a_field_states(head, depth),
            View::Record(..) | View::RecTy(..) => {
            View::Type(_) => Says::Data,
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            } else if self.states(its, depth + 1) {
            } else {
            } else {
            } else {
            } else {
            })
            }),
            });
            });
            });
            },
            },
            };
            };
        !matches!(self.view(head), View::Record(r, ..) if self.tc.field_hidden(r, k as u32))
        (self.ground && self.tc.m.terms.def(self.tc.m.terms.head_of(end)).is_some())
        (self.tc.m.reach(end, &mut Default::default()) <= level).then_some(end)
        *all.by_value.entry(ty).or_insert_with(|| {
        all
        all.dedup();
        crate::fields::private_field(self.tc, r).is_some()
        deep > 0
        done
        false
        for (k, named) in named.into_iter().enumerate() {
        for (k, named) in named.into_iter().enumerate() {
        head.tag() == Tag::Data && self.tc.m.aux(head) == self.kit.bottom.0.0
        if let Some(&known) = self.statements.judged.get(&head) {
        if m.terms.mentions(family, 0, 1) || m.terms.rooted(family) {
        if matches!(self.view(head), View::Record(.., args) if !args.is_empty()) && !self.ground {
        is
        kept!(self.statements.by_sides, says, {
        kept!(self.statements.by_sides, says, {
        kept!(self.statements.parts, it, {
        kept!(self.statements.predicates, r.0, {
        kept!(self.statements.sides, it, {
        kept!(self.statements.terms, it, {
        let (a, b, ty) = self.tc.ends(head)?;
        let (head, says) = known.unwrap_or_else(|| {
        let (level, x) = self.tc.rigid(dom);
        let (m, depth) = (&mut *self.tc.m, self.cx.depth as usize);
        let (mut records, mut at) = (Vec::new(), Vec::new());
        let (mut todo, mut left) = (vec![(it, 0)], PARTS);
        let (mut todo, mut left) = (vec![self.ty(it)], DEEP);
        let (mut types, mut at) = (Vec::new(), Vec::new());
        let (Says::Le(a, b) | Says::Eq(a, b)) = says else {
        let (ty, known) = self.statements.all[it.0 as usize];
        let all = &mut self.statements;
        let bottom = self.stated(self.kit.absurd);
        let deep = if self.may_be_put_off() {
        let done = work(self);
        let end = (self.tc.a_look(A_LOOK, |tc| tc.m.force(end))).or_broken(&self.broken)?;
        let end = self.tc.m.pi_cod(pi, x);
        let head = self.force(self.ty(it));
        let head = self.force(ty);
        let head = self.force(ty);
        let head = self.former(it);
        let head = self.former(it);
        let is = match self.statements.all[it.0 as usize].1 {
        let is = match self.view(head) {
        let its = self.statements.brought[it.0 as usize];
        let mut all = match self.says(it) {
        let named = self.tc.m.named_later(self.tc.m.tele(head, FIELDS));
        let named = self.tc.m.named_later(self.tc.m.tele(ty, which));
        let outer = std::mem::replace(&mut self.terms.brought, its);
        let says = self.says(it);
        let Statement { head, says, .. } = self.statement(it);
        let View::Ext(1, family, _) = self.view(head) else {
        let View::Pi(_, end) = self.view(pi) else {
        let View::Record(r, ..) = self.view(head) else {
        let View::Record(r, ..) = self.view(head) else {
        let x = match self.tc.mentions_its_variable(pi) {
        match self.statements.judged.len() as u64
        match self.view(head) {
        records.into_iter().any(|it| self.states(it, depth + 1))
        self.all.len() * 120 + (self.judged.len() + self.convert.len()) * 24
        self.descend();
        self.descend();
        self.made(Says::Eq(a, b), |s| {
        self.made(Says::Implies(it, bottom), |s| {
        self.made(Says::Le(a, b), |s| {
        self.statement(it).head
        self.statement(it).says
        self.statements.all[it.0 as usize].0
        self.statements.judged.insert(head, is);
        self.tc.m.pi_cod(pi, x)
        self.tc.m.terms.labels(self.tc.m.labels(head)).to_vec()
        self.terms.brought = outer;
        self.toil(4);
        self.toil(all.len() as u64 / 2);
        Some([ty, a, b])
        Statement { head, says }
        types
        while let Some((it, depth)) = todo.pop().filter(|_| left > 0) {
        while let Some(ty) = todo.pop().filter(|_| left > 0) {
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
        } else if !self.ground && (depth > deep || self.statements.judged.len() as u64 > TYPES) {
        } else {
        })
        })
        })
        })
        })
        })
        })
        })
        })
        })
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
    /// `a ≡ b`, at their type.
    /// `a ≤ b`.
    /// `it → ⊥`.
    /// a data type with no constructor, index or path
    /// A declared record at arguments is a call that a key may fit.
    /// a function of a dimension, a cofibration or a face, and other forms of the cube
    /// a function whose result type does not name its argument
    /// a record whose fields are public and name no earlier field: [`Search::parts`]
    /// A record with no field, or with fields of such records only.
    /// A statement is a stuck type, a path, data with indices, paths or no constructor, a record with a field that is a statement, a
    /// any other record
    /// at any type
    /// Brings into sight the terms that the statement names.
    /// data with no index or path that is a statement: [`Search::sides`]
    /// each field is written as a function type
    /// For `grind_qf`: the end of a function type, if it is a call that drops the argument.
    /// For a path type over a constant line, in head form: the type, and the ends.
    /// For each constructor of `Sum`, the types of its fields, if none names another.
    /// for orders, equations and denials: the first type that says so
    /// function into one, or data with no recursion in which each constructor has such a field (for `grind_qf`: any field).
    /// it is known only as a whole: a stuck type, data with indices or paths, a path over a line that moves
    /// its fields name no other and are statements, with a function somewhere inside
    /// Marks what `work` reads as the statement is marked.
    /// One number for all orders between the same two terms, and one for all equations.
    /// one whose result type does
    /// other data, a universe
    /// See `states`. The count of types is lowered only by a share under a tenth, and `grind_qf` has none.
    /// The call's author could write field `k` of this record type.
    /// The end of a function type at a new variable.
    /// The fields that are records are looked at last, so that a chain of records is not gone through.
    /// The head form of the type.
    /// The labels of a record type's fields.
    /// The number of a type of the context in hand, or over a lemma's variables.
    /// The statements inside a record, a sum or an implication. Equal ones in a row count once.
    /// The type as a term.
    /// The type as it was met.
    /// the type in head form
    /// The types of a telescope, each at new variables for the entries that it names.
    /// The types of the fields of `Each`.
    /// what brought each, with which its terms are marked however late they are read
    /// Whether the type is a named record that packages laws. A record is judged where it is first met.
    all: Vec<(Val, Option<(Val, Says)>)>,
    brought: Vec<Brought>,
    by_sides: Map<Says, St>,
    by_value: Map<Val, St>,
    Cube,
    Data,
    Each,
    Empty,
    Eq(N, N),
    fn a_field_states(&mut self, head: Val, depth: u32) -> bool {
    fn end_that_drops_it(&mut self, pi: Val, dom: Val) -> Option<Val> {
    fn holds_a_function(&mut self, it: St) -> bool {
    fn made(&mut self, says: Says, ty: impl FnOnce(&mut Self) -> Val) -> St {
    fn said_by(&mut self, head: Val) -> Says {
    fn states(&mut self, ty: Val, depth: u32) -> bool {
    ForAll,
    Implies(St, St),
    judged: Map<Val, bool>,
    Le(N, N),
    OfFunctions,
    OfStatements,
    Opaque,
    parts: Map<St, Rc<[St]>>,
    predicates: Map<u32, Option<Predicate>>,
    pub convert: Map<(St, St, bool), Option<bool>>,
    pub fn as_brought<T>(&mut self, it: St, work: impl FnOnce(&mut Self) -> T) -> T {
    pub fn bytes(&self) -> usize {
    pub fn denial(&mut self, it: St) -> St {
    pub fn each_entry(&mut self, ty: Val, which: u32) -> Vec<Val> {
    pub fn end_at_a_variable(&mut self, pi: Val, dom: Val) -> Val {
    pub fn equation(&mut self, a: N, b: N) -> St {
    pub fn first_to_say(&mut self, it: St) -> St {
    pub fn former(&mut self, it: St) -> Val {
    pub fn has_a_private_field(&mut self, head: Val) -> bool {
    pub fn holds_nothing(&mut self, ty: Val, deep: u32) -> bool {
    pub fn inner(&mut self, it: St) -> Vec<St> {
    pub fn is_a_statement(&mut self, it: St) -> Try<bool> {
    pub fn is_bottom(&mut self, it: St) -> bool {
    pub fn is_public(&self, head: Val, k: usize) -> bool {
    pub fn labels(&mut self, it: St) -> Vec<Name> {
    pub fn order(&mut self, a: N, b: N) -> St {
    pub fn parts(&mut self, it: St) -> Rc<[St]> {
    pub fn path_of(&mut self, head: Val) -> Option<[Val; 3]> {
    pub fn predicate(&mut self, it: St) -> Option<Predicate> {
    pub fn says(&mut self, it: St) -> Says {
    pub fn see_statement(&mut self, it: St) {
    pub fn see_the_name(&mut self, it: St) {
    pub fn sides(&mut self, it: St) -> Rc<[Option<Rc<[St]>>]> {
    pub fn stated(&mut self, ty: Val) -> St {
    pub fn statement(&mut self, it: St) -> Statement {
    pub fn ty(&self, it: St) -> Val {
    pub fn type_term(&mut self, it: St) -> N {
    pub head: Val,
    pub says: Says,
    Record,
    sides: Map<St, Rc<[Option<Rc<[St]>>]>>,
    Sum,
    terms: Map<St, N>,
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
#[derive(Clone, Copy, PartialEq)]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A type is read when it is first asked what it says.
//! Types as statements. What a type says does not depend on the case, so the table lasts for the search.
/// A named record that packages laws.
/// A type, numbered in the order in which it was met.
/// How deep a statement is taken apart, how many parts it may have, and how many types are judged.
/// How deep records that hold nothing may nest.
/// The steps in which to see that a line of types is constant.
const A_LOOK: u64 = 2_000;
const DEEP: u32 = 64;
const HOLLOW: u32 = 4;
const PARTS: u32 = 2_000;
const TYPES: u64 = 100_000;
impl Search<'_, '_, '_> {
impl Statements {
pub enum Predicate {
pub enum Says {
pub struct St(pub u32);
pub struct Statement {
pub struct Statements {
use antt_values::cube::FIELDS;
use antt_values::value::atom_bit;
use antt_values::{Lenv, Levels, Map, Name, Scope, Tag, Val, View};
use std::rc::Rc;
use super::terms::Brought;
use super::terms::N;
use super::told::Count;
use super::told::OrBroken;
use super::trail::kept;
use super::{Search, Stop, Try};
}
}
}
}
}
}
