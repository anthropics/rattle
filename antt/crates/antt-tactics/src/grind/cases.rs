





















                        .clone()
                        .map_or(Gives::Itself, Gives::Says),
                    (_, Some(sum)) => self.sides(sum)[k]
                    (Shape::Order(..), 0) => self.order(a, b),
                    (Shape::Order(..), _) => self.below(b, a),
                    (Some(n), _) => Gives::Form(n, c),
                    _ => Gives::Itself,
                    _ => None,
                    _ => self.equation(a, b),
                    let (x, v) = self.bind(place, con.names[j], of);
                    let [from, to] = [indices.get(j), to].map(|v| self.read(v, of));
                    let of = self.tc.m.entry_type(ty, cons[k], j, |_, i| values[i]);
                    let of = self.tc.m.entry_type(ty, INDICES, j, |_, i| indices.get(i));
                    let rest = &mut |s: &mut Self| s.part_by_part(whole, parts, done.clone(), how);
                    let says = self.equation(from, to);
                    let to = self.tc.m.eval_with(at, &values, to);
                    None => (self.with_no_branch(goal, true).err()).unwrap_or(Next::Nothing),
                    None if due && self.open_a_layer()? || self.invert_matches()? => Next::More,
                    None if let Some(p) = self.at_hand(whole) => Next::Proved(p),
                    None if self.conclude()? => Next::More,
                    Pf::Val(v, _) => Some(self.read(v, ty)).filter(|&n| self.is_seen(n)),
                    return self.in_each_case(it, (whole, true), rest);
                    self.way.depth.0 += u64::from(branches);
                    Some(no) => Next::Proved(self.absurd(no, self.ty(whole))),
                    values.push(v);
                    vars.push(self.bind(place, Name(0), self.ty(says)).0);
                    vars.push(x);
                (by, ty, term, Some(says))
                (s.way.alone.0, s.used.splits) = (s.way.alone.0 + alone, s.used.splits - alone);
                (self.term(n), self.type_head(n), Some(n), None)
                ..
                // (a sum whose other sides closed with no split has not branched; but a lemma may feed itself by such sums)
                [0, 1].map(|k| self.lam(each[k].0.place, &each[k].0.vars, each[k].1, Of::Untold));
                _ => done.push(self.under(|s, _| how.0(s, done.len()))?),
                body,
                by_the_text: false,
                chain,
                false => self.node(*n).chain.saturating_add(1),
                fields,
                for (j, &to) in data.info().cons[cons[k] as usize].target.iter().enumerate() {
                for j in 0..con.fields.len() {
                Gives::Says([says].into())
                indices,
                is,
                let (k, [done, part]) = (s.way.path.last().expect("a case").k, *s.way.done.get());
                let alone = u64::from(last && s.used.splits == made);
                let at = Scope::empty(Lenv::of(self.tc.m.part(ty, 0)));
                let at = self.tc.m.push_all(at, self.tc.m.params(ty).iter());
                let c = ConId(data.first_con.0 + cons[k]);
                let con = &data.cons[cons[k] as usize];
                let data = self.tc.m.data(antt_values::DataId(self.tc.m.aux(ty)));
                let denied = matches!((shape, k), (Shape::Equal(..), 1));
                let denied = s.a_denial(which, [x, y], &[p], Of::Untold);
                let due = self.facts.opened.at() < self.of_splits.opened;
                let e = s.by(K::BothWays, &[x, y, p, q], Of::Untold);
                let given = |by| !matches!(s.proofs.row(by).is, Pf::App(..));
                let indices = self.tc.m.indices(ty);
                let last = k > 0 && k as u64 + 1 == cases;
                let last = last && matches!(it, Split::Sum(_, by) if given(by));
                let n = self.compare(a, b);
                let part = part / cases;
                let says = if denied { self.denial(says) } else { says };
                let says = match (shape, k) {
                let step = s.enter(it, &shape, k, place)?;
                let term = match self.proofs.row(by).is {
                let ty = self.former(says);
                match (term, sum) {
                next = (self.the_last_that_served()).map_or(next, |it| Next::Split(it, true));
                next = match self.clash() {
                Next::Proved(p) => return Ok(p),
                Next::Split(it, branches) => {
                Ok((step, close(s)?))
                ref cons,
                return Err(Stop::Count(Count::Splits { too_deep }));
                return Ok(p);
                s.app(no, &[denied], of)
                s.app(yes, &[e], of)
                s.way.done.set([done + k as u64 * part, part]);
                s.way.wide.0 |= part == WHOLE && cases >= WIDE;
                self.met.wants.wide |= self.tries == 0 && self.may_fit_wider();
                self.see(n);
                self.settle()?;
                self.splits.field_of.insert(field, *n);
                Shape::Data { .. } => unreachable!(),
                Shape::Equal(a, b) => self.by_equality(a, b, goal, both),
                Shape::Order(a, b) => self.le_cases(a, b, goal, both),
                sum,
                tall: 0,
                term,
                true => self.node(*n).chain.max(1),
                ty,
                under: step.place,
                vars.push(self.bind(place, Name(0), self.ty(says)).0);
                || self.tries == 0 && self.steps() > self.round.1 && !self.gets_on();
                }
                }
                }
                }
                };
                };
                };
            (it.term, it.atoms[0] as usize)
            _ => 2,
            Case {
            cons,
            each.push((step, p));
            for field in self.fields(value).to_vec() {
            gives,
            if !self.proofs.names(p, step.place) {
            if branches {
            if shares && matches!(next, Next::Nothing) && parts - done.len() > 1 {
            if too_deep || few || self.used.splits > self.most(SPLITS) {
            is: whole,
            k,
            let (cx, ty, kit) = (s.cx, s.ty(whole), &s.kit);
            let (e, _) = self.bind(place, Name(0), self.ty(says));
            let (h, _) = s.bind(place, Name(0), s.ty(says));
            let (says, by) = (self.stated(self.proofs.var(x).ty), self.variable(x));
            let (step, p) = self.under(|s, place| {
            let [a, b] = [0, 1].map(|x| exs.mk(Ex::At(x)));
            let [less, more] = [(a, b), (b, a)].map(|(a, b)| (false, exs.mk(Ex::Suc(a)), b, 1));
            let body = work(s, p);
            let both =
            let chain = match self.how.means.flat_cases {
            let facts = [[less, same(-1)], [more, same(1)], [less, more]][which];
            let few = (1..self.used.splits).contains(&self.way.last_split.0)
            let indices = fields.split_off(fields.len() - indices);
            let is = term.and_then(|_| fields.pop());
            let it = added_up(self.tc, &mut self.kit, &exs, &facts);
            let mut exs = Exs::default();
            let mut fields = step.vars.to_vec();
            let mut next = Next::More;
            let p = s.close(goal)?;
            let p = s.variable(h);
            let p = self.as_path(p, *n, value);
            let p = self.variable(e);
            let same = s.assuming(down, &mut |s, q| {
            let same = |k| (true, a, b, k);
            let says = self.below(u, v);
            let says = self.equation(*n, value);
            let too_deep = self.is_too_deep();
            let value = self.read(value, *ty);
            let value = self.tc.m.con_value(*c, &values);
            match next {
            of,
            Of::Type(goal),
            Ok(s.teaches(goal, p))
            on,
            part: whole,
            Pf::Cases(Rc::new(Cases { on, ty, goal, each })),
            place,
            return match *shape {
            s.how.means.unread && s.tc.a_look(A_LOOK, |tc| no_value(tc, kit, cx, ty)) == Some(true)
            s.lam(place, &[h], body, Of::Untold)
            s.le_cases(b, a, goal, [same, less])
            s.tries_wait_again();
            s.way.depth.0 += u64::from(branches);
            self.assuming(says, &mut |s, p| {
            self.cut(Count::Splits { too_deep });
            self.join(p);
            self.know(says, by, From::Case)?;
            self.note_served(it);
            self.note_split(*n);
            self.see(value);
            self.shape(it, goal.is).len().max(1) as u64,
            self.terms.brought = Brought {
            self.used.splits += 1;
            self.used.splits,
            Shape::Data {
            Shape::Data { cons, .. } => cons.len(),
            Shape::Order(a, b) | Shape::Equal(a, b) => {
            Split::Equal(a, b) if self.is_small(goal) => return Shape::Equal(a, b),
            Split::Family(says, by) => (by, self.former(says), None, None),
            Split::Order(a, b) if self.is_small(goal) => return Shape::Order(a, b),
            Split::Order(a, b) | Split::Equal(a, b) => {
            Split::Sum(says, by) => {
            Split::Term(n) => (self.term(n), self.type_head(n), Some(n), None),
            sum,
            term,
            ty,
            unreachable!("data")
            vars.push(e);
            vars: vars.into(),
            while shares && !done.is_empty() && matches!(next, Next::More) {
            }
            }
            }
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
            })
            });
            })?;
            };
            };
            };
        &mut self,
        &mut self,
        (goal, searches): (St, bool),
        )
        );
        close: Closes<Self>,
        cons: Vec<u32>,
        for &x in &step.vars[..facts] {
        for k in 0..shape.len() {
        how: Parts<Self>,
        if branches {
        if let (Gives::Form(n, c), Shape::Data { ty, .. }) = (&gives, shape) {
        if searches {
        if too_deep {
        it: Split,
        let ([x, y], of) = ([a, b].map(|n| self.term(n)), Of::Type(goal));
        let (a, b, ty) = (self.term(a), self.term(b), self.a_type(goal));
        let (cases, made) = (
        let (done, took) = (self.way.done.get()[0], self.steps() - self.round.0);
        let (mut vars, mut values) = (Vec::new(), Vec::new());
        let (on, ty, term, sum) = match it {
        let (shape, mut each) = (self.shape(it, goal), Vec::new());
        let (term, first) = self.of_splits.denials[which].unwrap_or_else(|| {
        let (up, down) = (self.order(a, b), self.order(b, a));
        let [less, more] = [(a, b, 0), (b, a, 1)].map(|(u, v, which)| {
        let any = |s: &mut Self| {
        let case = |(step, body): (Step, P)| {
        let cons = own.map(|it| it.1).collect();
        let each = each.into_iter().map(case).collect();
        let f = self.pf(Pf::Tm(term), Of::Untold);
        let facts = vars.len();
        let first = self.assuming(up, &mut |s, p| {
        let gives = match *shape {
        let goal = Goal {
        let indices = self.tc.m.indices(ty).len();
        let more = self.suc(a);
        let on = since >= (WHOLE - done) / if self.way.wide.0 { times } else { 8 };
        let own = (self.tc.m.data(d).cons.iter().zip(0..)).filter(|it| it.0.sort == sort);
        let Shape::Data { on, ty, term, .. } = *shape else {
        let shares = (self.learns(goal) || any(self)) && !self.witnesses.unopened.0;
        let since = done.saturating_sub(std::mem::replace(&mut self.round.2, done));
        let step = Step {
        let times = (self.until.saturating_sub(self.steps()) / took.max(1)).max(8);
        let too_deep = !self.ground && self.way.depth.0 - self.way.alone.0 >= self.tc.more(DEPTH);
        let ty = self.ty(goal);
        let View::Data(d, sort, ..) = self.view(ty) else {
        match self {
        mut done: Vec<P>,
        Ok(how.1(self, done))
        Ok(self.by_each_case(&shape, ty, each))
        Ok(step)
        on
        on: P,
        parts: usize,
        self.app(f, &[&[both[first], both[1 - first]], from].concat(), of)
        self.by(K::LeCases, &[a, b, ty, l, r], Of::Type(goal))
        self.in_each_case(it, (goal.is, true), &mut |s| {
        self.le_cases(a, b, goal, [first, more])
        self.of_splits.denials[which] = Some((term, first));
        self.order(more, b)
        self.pf(
        self.probe();
        self.probe();
        self.probe();
        self.probe();
        self.round.1 += u64::from(on) * took;
        self.split_so(it, goal, true)
        self.under(|s, place| {
        self.way.path.push(step.clone());
        Shape::Data {
        sum: Option<St>,
        term: Option<N>,
        too_deep
        ty: Val,
        while done.len() < parts {
        whole: St,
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
    &'x dyn Fn(&mut S, usize) -> Try<P>,
    &'x dyn Fn(&mut S, Vec<P>) -> P,
    ) -> Try<P> {
    ) -> Try<P> {
    /// `a < b`.
    /// `branches`: more than one case may stay open, so the split counts.
    /// `searches`: its cases tell something of its term, so it is noted as having served.
    /// A case that is proved without what the split gave proves the goal alone.
    /// A function of a proof of the statement; `work` gives its body.
    /// At the pace since it was last asked, the cases that are left take no more than eight times as long; or, under a first split of
    /// Binds what case `k` gives, and takes it in as facts.
    /// By `which`, at these numbers and proofs: `a < b → a ≡ b → ⊥`; the same from `b < a`; `a < b → b < a → ⊥`.
    /// For a goal above `Type 0`, numbers are split by `compare`.
    /// it has to be a case of the same split
    /// many cases, no more than half the steps that are left. Then the round is given as much again as it has taken.
    /// Proves `whole` from so many parts, each from the same facts. The records that one part has opened, the splits that it has left
    /// Proves the goal in each case, with all means.
    /// the eliminator of `ty` at `on`; with a term, each case knows that it is the constructor at the fields
    /// The proof of `goal`, from one in each case.
    /// what it binds: an order or an equation; or the fields, the equations of the indices, and last that of the term if there is one
    /// with one case and the split that it needed serve those after it.
    Data {
    Equal(N, N),
    fn by_equality(&mut self, a: N, b: N, goal: Val, [yes, no]: [P; 2]) -> P {
    fn gets_on(&mut self) -> bool {
    fn le_cases(&mut self, a: N, b: N, goal: Val, [l, r]: [P; 2]) -> P {
    Form(N, ConId),
    Itself,
    Order(N, N),
    pub fn a_denial(&mut self, which: usize, both: [P; 2], from: &[P], of: Of) -> P {
    pub fn assuming(&mut self, says: St, work: &mut dyn FnMut(&mut Self, P) -> P) -> P {
    pub fn below(&mut self, a: N, b: N) -> St {
    pub fn by_each_case(&mut self, shape: &Shape, goal: Val, each: Vec<(Step, P)>) -> P {
    pub fn enter(&mut self, of: Split, shape: &Shape, k: usize, place: Under) -> Try<Step> {
    pub fn in_each_case(
    pub fn is_too_deep(&mut self) -> bool {
    pub fn len(&self) -> usize {
    pub fn part_by_part(
    pub fn shape(&mut self, it: Split, goal: St) -> Shape {
    pub fn split(&mut self, it: Split, goal: Goal) -> Try<P> {
    pub fn split_so(&mut self, it: Split, goal: Goal, branches: bool) -> Try<P> {
    pub gives: Gives,
    pub k: usize,
    pub of: Split,
    pub place: Under,
    pub vars: Rc<[V]>,
    Says(Rc<[St]>),
    }
    }
    }
    }
    }
    }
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
#[derive(Clone)]
#[derive(Clone)]
#[derive(Clone)]
);
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The cases of a split: what each binds and knows, and the proof that is made of theirs.
/// A case that has been entered.
/// A split as it is made.
/// All cases of a round as a number, of which each case has its part.
/// From so many cases on, a split takes long in any order.
/// How to prove part number k, and the whole from the proofs of the parts.
/// The count of splits in a search, and how deep they may nest.
/// The steps in which to see that a record asks for no value.
/// What another case has to know to stand in for this one.
const A_LOOK: u64 = 5_000;
const DEPTH: u64 = 60;
const SPLITS: u64 = 600;
const WIDE: u64 = 32;
impl Search<'_, '_, '_> {
impl Shape {
pub const WHOLE: u64 = 1 << 60;
pub enum Gives {
pub enum Shape {
pub struct Step {
pub type Closes<'x, S> = &'x mut dyn FnMut(&mut S) -> Try<P>;
pub type Parts<'x, S> = (
use antt_values::cube::INDICES;
use antt_values::{ConId, Lenv, Name, Scope, Val, View};
use crate::omega::kit::K;
use crate::omega::write::{Exs, Node as Ex};
use std::rc::Rc;
use super::facts::From;
use super::plain::no_value;
use super::proof::{Case, Cases, Of, P, Pf, Under, V};
use super::says::St;
use super::search::Goal;
use super::splits::{Next, Split};
use super::sums::added_up;
use super::terms::{Brought, N};
use super::told::Count;
use super::{Search, Stop, Try};
}
}
}
}
}
