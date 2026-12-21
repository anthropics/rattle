// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The parts of a goal. All are looked at before any is solved.

use super::kit::K;
use super::means::Refusal;
use super::proof::{Node, Pf};
use super::read::Stated;
use super::solve::{Came, From, Gives, How, Hyp};
use super::{Call, SHARE, told};
use crate::Res;
use crate::fields;
use antt_values::{Binder, ConId, Cx, Labels, Name, Sort, Tm, Val, View};

/// Past so many parts a goal has [`SHARE`] steps.
pub const PARTS: u32 = 64;

/// A step of the way from a proof of the goal to a part.
#[derive(Clone, Copy)]
pub enum Step {
    Field(Name),
    /// the context under the binder
    Under(Cx),
}

/// Where the part in hand lies.
#[derive(Default)]
pub struct Place {
    pub way: Vec<Step>,
    /// of the variables that were bound since the call's context
    pub names: Vec<Name>,
    /// the variables that stand for proofs of earlier fields: each context, with the way to the field
    pub stand_ins: Vec<(Cx, Vec<Step>)>,
    /// The part, and what a rule has turned it into. A statement that is proved for it is told as the part.
    pub part: Option<(Cx, Val)>,
    pub turned: Option<Val>,
    /// its number among the statements, and how many there are
    pub statement: [usize; 2],
    /// the data type of the sum in which it lies: one of another type is not read there
    sum: Option<u32>,
    /// how many parts were met, and the steps at the first
    parts: (u32, u64),
}

/// A part with its type, by its place among the plans.
type Id = usize;

#[derive(Clone)]
enum Plan {
    Stated(Stated),
    /// the rule, and its premise
    Turned(Pf, Id),
    /// Each field; none from the first that names an earlier one.
    Record(Labels, Vec<Id>),
    Function(Name, Cx, Id),
    Sum(std::rc::Rc<Sides>),
}

struct Sides {
    /// Those that are decided, then one of another kind: the link that leads to it, and the part.
    all: Vec<(usize, Id)>,
    /// Each a constructor, and the link around it; 0 is the goal.
    links: Vec<(ConId, usize)>,
    decided: usize,
    dropped: bool,
}

#[derive(Default)]
pub struct Plans(Vec<(Val, Plan)>);

impl Place {
    /// All but the stacks, and their heights.
    pub fn mark(&self) -> (Place, [usize; 3]) {
        let heights = [self.way.len(), self.names.len(), self.stand_ins.len()];
        let (way, names, stand_ins) = Default::default();
        (
            Place {
                way,
                names,
                stand_ins,
                ..*self
            },
            heights,
        )
    }

    pub fn back_to(&mut self, (was, [way, names, stand_ins]): (Place, [usize; 3])) {
        self.way.truncate(way);
        self.names.truncate(names);
        self.stand_ins.truncate(stand_ins);
        (self.part, self.turned, self.statement) = (was.part, was.turned, was.statement);
    }
}

impl Call<'_, '_, '_> {
    /// One pass over the whole goal.
    pub fn pass(&mut self) -> Res<Tm> {
        let parts = (0, self.tc.steps());
        self.place = Place {
            parts,
            ..Place::default()
        };
        self.hand.binders.clear();
        self.plans.0.clear();
        let plan = self.look(self.cx, self.goal, true)?;
        self.place.statement = [0, self.place.statement[1]];
        self.solved(self.cx, plan)
    }

    fn a_part(&mut self) -> Res {
        // (what lies deep holds much of the stack, and its way is long to tell)
        self.toil((self.place.way.len() + self.place.names.len()) as u64 / 64);
        let (parts, from) = &mut self.place.parts;
        *parts += 1;
        match *parts > PARTS && self.tc.steps() - *from > SHARE {
            true => Err(told::too_many_parts(self.tc)),
            false => Ok(()),
        }
    }

    /// `work` under one more variable, which is at hand.
    fn under<T>(&mut self, inner: Cx, name: Name, work: impl FnOnce(&mut Self) -> T) -> T {
        self.place.names.push(name);
        let it = self.innermost(inner);
        self.hand.binders.push(it);
        let done = work(self);
        self.place.names.pop();
        self.hand.binders.pop();
        done
    }

    fn along<T>(&mut self, step: Step, work: impl FnOnce(&mut Self) -> T) -> T {
        self.place.way.push(step);
        let done = work(self);
        self.place.way.pop();
        done
    }

    /// `whole`: no rule has made it, so rules may turn it, and it may be of any kind.
    fn look(&mut self, cx: Cx, ty: Val, whole: bool) -> Res<Id> {
        self.tc.m.deeper();
        self.a_part()?;
        let plan = if let Some(it) = self.statement(cx, ty) {
            self.place.statement[1] += usize::from(whole);
            Plan::Stated(it)
        } else if let Some((rule, premise)) = self.backward(cx, ty, whole) {
            self.place.statement[1] += 1;
            Plan::Turned(rule, self.look(cx, premise, false)?)
        } else {
            let head = self.tc.m.force(ty);
            match self.tc.m.view(head) {
                View::RecTy(..) => self.fields(cx, (ty, head), whole)?,
                View::Record(..) => {
                    let plan = self.fields(cx, (ty, head), whole);
                    // (a function may end in the record, of which a field is not read)
                    self.a_function_may_turn |= whole && plan.is_err();
                    plan?
                }
                View::Pi(..) if whole && let Some((dom, pi)) = self.tc.term_pi(head) => {
                    let name = self.tc.m.terms.binder(self.tc.m.text_in(pi));
                    let (inner, x) = self.tc.m.assume(cx, dom);
                    let cod = self.tc.m.pi_cod(pi, x);
                    let look =
                        |it: &mut Self| it.under(inner, name, |it| it.look(inner, cod, true));
                    Plan::Function(name, inner, self.along(Step::Under(inner), look)?)
                }
                View::Data(..) if whole && !self.for_search => self.sides_of(cx, ty, head)?,
                _ => return Err(self.not_read(cx, ty)),
            }
        };
        self.plans.0.push((ty, plan));
        Ok(self.plans.0.len() - 1)
    }

    fn backward(&mut self, cx: Cx, ty: Val, whole: bool) -> Option<(Pf, Val)> {
        whole.then_some(())?;
        let mut rules = self.listed_lemmas().to_vec();
        if self.later.turns {
            // (a function that the goal binds turns no part of it)
            let binders = std::mem::take(&mut self.hand.binders);
            let mut laid = self.laid_out(true);
            self.add_fields(cx, true, &mut laid);
            self.hand.binders = binders;
            rules.extend(self.functions(&laid.items));
            self.large = laid.missed.and_then(|it| Some((cx, *it.large.first()?)));
        }
        rules.iter().any(|it| it.backward).then_some(())?;
        self.turned_backward(cx, &rules, ty)
    }

    /// A field that names an earlier one is looked at with variables for the proofs.
    fn fields(&mut self, cx: Cx, (ty, head): (Val, Val), whole: bool) -> Res<Plan> {
        let declared = fields::declared_record(self.tc.m, head);
        if declared.is_some_and(|r| fields::private_field(self.tc, r).is_some()) {
            return Err(self.not_read(cx, ty));
        }
        let (at, types, labels) = self.tc.m.record_fields(head).expect("a record");
        let (names, had) = (self.tc.m.terms.labels(labels), self.place.stand_ins.len());
        let (mut plans, mut earlier, mut under, mut free) = (Vec::new(), Vec::new(), cx, true);
        let named = named_later(self, types);
        let mut each = |call: &mut Self| {
            for (k, (&field, &label)) in types.iter().zip(names).enumerate() {
                free &= !call.tc.m.terms.mentions(field, 0, k as u32);
                let field = call.tc.m.eval_with(at, &earlier, field);
                let plan = call.along(Step::Field(label), |it| it.look(under, field, whole))?;
                plans.extend(free.then_some(plan));
                earlier.push(Val::DEAD);
                if named[k] {
                    (under, earlier[k]) = call.tc.m.assume(under, field);
                    let name = format!("proof{}", call.place.stand_ins.len());
                    let way = [&call.place.way[..], &[Step::Field(label)]].concat();
                    call.place.names.push(call.tc.m.name(&name));
                    call.place.stand_ins.push((under, way));
                    free = false;
                }
            }
            Ok(())
        };
        let done: Res = each(self);
        let names = self.place.names.len() - (self.place.stand_ins.len() - had);
        self.place.names.truncate(names);
        self.place.stand_ins.truncate(had);
        done.map(|()| Plan::Record(labels, plans))
    }

    /// Nested sums of one data type are one list of sides.
    fn sides_of(&mut self, cx: Cx, ty: Val, head: Val) -> Res<Plan> {
        let (zero, sort) = (self.tc.m.level_nat(0), self.tc.m.sort_of(cx.depth, head));
        let (data, around) = (self.tc.m.aux(head), self.place.sum);
        if self.sides(head).is_none()
            || sort != Sort::Kan(zero)
            || around.is_some_and(|it| it != data)
        {
            return Err(self.not_read(cx, ty));
        }
        let (mut all, mut others, mut dropped) = (Vec::new(), Vec::new(), false);
        let (mut todo, mut links) = (vec![(0, head)], vec![(self.kit.suc, 0)]);
        while let Some((way, side)) = todo.pop() {
            self.tc.m.deeper();
            self.a_part()?;
            let form = self.tc.m.force(side);
            let alike = matches!(self.tc.m.view(form), View::Data(d, ..) if d.0 == data);
            if alike {
                for (c, it) in self.sides(form).expect("a sum").into_iter().rev() {
                    todo.push((links.len(), it));
                    links.push((c, way));
                }
                continue;
            }
            let count = self.place.statement[1];
            self.place.sum = Some(data);
            let looked = self.look(cx, side, true);
            self.place.sum = around;
            match looked {
                Ok(it) if self.is_decided(it) => all.push((way, it)),
                Ok(it) => others.push((way, it)),
                Err(no) if no.code == told::NOT_READ => {
                    (dropped, self.place.statement[1]) = (true, count)
                }
                Err(no) => return Err(no),
            }
        }
        if others.len() > 1 || all.is_empty() && others.is_empty() {
            return Err(self.not_read(cx, ty));
        }
        let decided = all.len();
        all.extend(others);
        Ok(Plan::Sum(
            Sides {
                all,
                links,
                decided,
                dropped,
            }
            .into(),
        ))
    }

    /// A statement, or a structural record of such in which no field names another.
    fn is_decided(&mut self, it: Id) -> bool {
        self.tc.m.deeper();
        match self.plans.0[it].clone() {
            (_, Plan::Stated(_)) => true,
            (ty, Plan::Record(labels, fields)) => {
                let head = self.tc.m.force(ty);
                matches!(self.tc.m.view(head), View::RecTy(..))
                    && fields.len() == self.tc.m.terms.labels(labels).len()
                    && fields.iter().all(|&it| self.is_decided(it))
            }
            _ => false,
        }
    }

    fn solved(&mut self, cx: Cx, it: Id) -> Res<Tm> {
        self.tc.m.deeper();
        self.a_part()?;
        let (ty, plan) = self.plans.0[it].clone();
        let told_as_it = !matches!(plan, Plan::Record(..) | Plan::Function(..));
        if told_as_it && self.place.part.is_none() {
            (self.place.part, self.place.turned) = (Some((cx, ty)), None);
            self.place.statement[0] += 1;
            let done = self.by_plan(cx, ty, plan);
            self.place.part = None;
            return done;
        }
        self.by_plan(cx, ty, plan)
    }

    fn by_plan(&mut self, cx: Cx, ty: Val, plan: Plan) -> Res<Tm> {
        match plan {
            Plan::Stated(says) => self.stated(cx, says, ty),
            Plan::Turned(rule, premise) => {
