







































                        call.look_again(cx, field)?
                        Err(self.not_read(cx, ty))
                        let field = call.tc.m.eval_with(at, &earlier, types[k]);
                        self.later.dropped_a_side = true;
                        |it: &mut Self| it.under(inner, name, |it| it.look(inner, cod, true));
                    && fields.iter().all(|&it| self.is_decided(it))
                    && fields.len() == self.tc.m.terms.labels(labels).len()
                    (dropped, self.place.statement[1]) = (true, count)
                    (under, earlier[k]) = call.tc.m.assume(under, field);
                    .map_err(|_| told::ill_typed(self.tc, cx, proof, field))?;
                    // (a function may end in the record, of which a field is not read)
                    call.place.names.push(call.tc.m.name(&name));
                    call.place.stand_ins.push((under, way));
                    done => done,
                    Err(no) if sides.dropped && no.looked() => {
                    free = false;
                    let (inner, x) = self.tc.m.assume(cx, dom);
                    let cod = self.tc.m.pi_cod(pi, x);
                    let less = Stated::Le(call.next(b), a);
                    let look =
                    let name = format!("proof{}", call.place.stand_ins.len());
                    let name = self.tc.m.terms.binder(self.tc.m.text_in(pi));
                    let plan = self.fields(cx, (ty, head), whole);
                    let proof = call.out_of_one(cx, (says, ty), (less, h))?;
                    let way = [&call.place.way[..], &[Step::Field(label)]].concat();
                    links.push((c, way));
                    None => self.along(Step::Under(planned), solve)?,
                    None => {
                    Plan::Function(name, inner, self.along(Step::Under(inner), look)?)
                    plan?
                    self.a_function_may_turn |= whole && plan.is_err();
                    Some(&it) => it,
                    Some(_) => solve(self)?,
                    todo.push((links.len(), it));
                    yes(call, cx, proof)
                    }
                    }
                (self.tc.check(cx, proof, field))
                (sides.all[..sides.decided].iter()).for_each(|it| self.leaves(it.1, &mut leaves));
                ..*self
                .given
                .proof;
                [a, b],
                _ => return Err(self.not_read(cx, ty)),
                all,
                continue;
                cx,
                decided,
                dropped,
                earlier.push(Val::DEAD);
                earlier[k] = self.tc.m.later_in(cx.env, proof);
                equal(call, cx, proof)
                Err(no) => return Err(no),
                Err(no) if no.code == told::NOT_READ => {
                for (c, it) in self.sides(form).expect("a sum").into_iter().rev() {
                free &= !call.tc.m.terms.mentions(field, 0, k as u32);
                goal,
                if named[k] {
                let (mut leaves, before) = (Vec::new(), self.place.statement[0] - 1);
                let (proof, rule) = (self.solved(cx, premise)?, self.written(cx, rule));
                let [a, b] = [a, b].map(|it| call.pf(Node::Val(it)));
                let apart = self.denial(cx, ty);
                let body = match self.place.part {
                let denied = call.out_of_one(cx, (Stated::NotEq(a, b), denial), (less, h))?;
                let done = self.side(cx, ty, &sides, 0);
                let field = call.tc.m.eval_with(at, &earlier, field);
                let head = self.tc.m.force(ty);
                let it = call.pf(Node::App(shared, vec![denied]));
                let less = Stated::Le(call.next(x), y);
                let plan = call.along(Step::Field(label), |it| it.look(under, field, whole))?;
                let plan = match plans.get(k) {
                let proof = call.by(K::BothWays, &[a, b, p, q]);
                let solve = |it: &mut Self| it.under(planned, name, |it| it.solved(planned, body));
                links,
                match done {
                matches!(self.tc.m.view(head), View::RecTy(..))
                names,
                None => self.along(Step::Field(label), solve),
                Ok((call.solved(cx, plan)?, call.plans.0[plan].0))
                Ok(call.written(cx, it))
                Ok(it) => others.push((way, it)),
                Ok(it) if self.is_decided(it) => all.push((way, it)),
                Ok(self.tc.app(rule, &[proof]))
                Ok(self.tc.m.out().lam(name, Binder::Term, body))
                plans.extend(free.then_some(plan));
                self.equal_or_apart(cx, goal, [a, b, apart], yes, |call, cx, _| no(call, cx))
                self.equal_or_apart(cx, goal, [a, b, ty], |call, cx, _| no(call, cx), yes)
                self.place.statement[0] = before + leaves.len();
                self.place.turned = Some(self.plans.0[premise].0);
                Some(_) => solve(self),
                stand_ins,
                View::Data(..) if whole && !self.for_search => self.sides_of(cx, ty, head)?,
                View::Pi(..) if whole && let Some((dom, pi)) = self.tc.term_pi(head) => {
                View::Record(..) => {
                View::RecTy(..) => self.fields(cx, (ty, head), whole)?,
                way,
                |call, cx, _| no(call, cx),
                |call, cx, h| {
                }
                }
                }
                }
                }
                }
                },
                };
                };
            (_, Plan::Record(_, fields)) => fields.iter().for_each(|&it| self.leaves(it, all)),
            (_, Plan::Stated(_)) => true,
            (c, link) = sides.links[link];
            (self.place.part, self.place.turned) = (Some((cx, ty)), None);
            (ty, Plan::Record(labels, fields)) => {
            (ty, Plan::Stated(says)) => all.push((says, ty)),
            ),
            ..How::default()
            ..Place::default()
            .collect();
            .into(),
            .map(|(&label, it)| (label, self.built(it, proofs)))
            .then_some(())?;
            // (a function that the goal binds turns no part of it)
            // (a successor may have computed a division by 0)
            // (only what has been checked is computed with)
            _ => Err(told::too_many_parts(self.tc)),
            _ => false,
            _ => unreachable!("it is decided"),
            body(call, inner, it)
            call.either(cx, goal, [b, a], both, below([a, b]))
            Came::Proof(it) => Ok(it),
            cx,
            done
            earlier.for_each(|x| named[(k - 1 - x) as usize] = true);
            earlier.push(Val::DEAD);
            Err(no) => self.by_what_it_denies(cx, says, ty, &no).ok_or(no),
            false => Ok(()),
            for (k, (&field, &label)) in types.iter().zip(names).enumerate() {
            got.pop();
            got.push(proof);
            heights,
            if alike {
            if named[k] {
            let (proof, field) = done?;
            let alike = matches!(self.tc.m.view(form), View::Data(d, ..) if d.0 == data);
            let binders = std::mem::take(&mut self.hand.binders);
            let both = |call: &mut Self, cx, q| {
            let c;
            let count = self.place.statement[1];
            let done = call.decide(cx, goal, (sides, k), rest, got);
            let done = self.by_plan(cx, ty, plan);
            let done: Res<(Tm, Val)> = match self.place.part {
            let earlier = call.tc.m.terms.all_free(ty).into_iter().filter(|&x| x < k);
            let form = self.tc.m.force(side);
            let head = self.tc.m.force(ty);
            let it = call.hand.items[*call.hand.binders.last().expect("bound")]
            let looked = self.look(cx, side, true);
            let mut laid = self.laid_out(true);
            let mut leaves = Vec::new();
            let proof = call.by_all_means(cx, Stated::Absurd, absurd);
            let proof = self.built(sides.all[k].1, &mut got.iter());
            let proof = self.written(cx, proof);
            let solve = |call: &mut Self| {
            match looked {
            match self.tc.m.view(head) {
            move |call: &mut Self, cx, h| {
            Ok(())
            Ok(call.written(cx, proof.map_err(|_| crate::No::declined(""))?))
            Ok(proof) => Ok(self.written(cx, proof)),
            parts,
            past_the_counts: true,
            Place {
            Plan::Function(name, planned, body) => {
            Plan::Record(labels, plans) => self.record(cx, ty, labels, &plans),
            Plan::Stated(it)
            Plan::Stated(says) => self.stated(cx, says, ty),
            Plan::Sum(sides) => {
            Plan::Turned(rule, premise) => {
            Plan::Turned(rule, self.look(cx, premise, false)?)
            proof = self.tc.mk(antt_values::Node::Con(c, &[proof]));
            return *proofs.next().expect("a proof for each statement");
            return done;
            return Err(self.not_read(cx, ty));
            return Err(self.not_read(cx, ty));
            return Err(self.not_read(cx, ty));
            return Ok(known);
            return Ok(self.injected(sides, sides.all[k].0, proof));
            return self.decide(cx, goal, (sides, k), &leaves, &mut Vec::new());
            rules.extend(self.functions(&laid.items));
            self.a_part()?;
            self.add_fields(cx, true, &mut laid);
            self.hand.binders = binders;
            self.large = laid.missed.and_then(|it| Some((cx, *it.large.first()?)));
            self.leaves(sides.all[k].1, &mut leaves);
            self.place.part = None;
            self.place.statement[0] += 1;
            self.place.statement[1] += 1;
            self.place.statement[1] += usize::from(whole);
            self.place.sum = around;
            self.place.sum = Some(data);
            self.place.turned.is_none() || self.place.part.is_none(),
            self.tc.m.deeper();
            self.tc.m.deeper();
            Sides {
            Stated::Absurd => no(self, cx),
            Stated::Eq(a, b) => {
            Stated::Le(a, b) => self.either(cx, goal, [a, b], yes, |call, cx, _| no(call, cx)),
            Stated::NotEq(a, b) => {
            Stated::NotLe(a, b) => self.either(
            sums: true,
            terms.push(proof);
            true => Err(told::too_many_parts(self.tc)),
            ty,
            || around.is_some_and(|it| it != data)
            || sort != Sort::Kan(zero)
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
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        (
        (matches!(says, Stated::NotLe(..) | Stated::NotEq(..)) && no.wants_a_premise())
        (self.part, self.turned, self.statement) = (was.part, was.turned, was.statement);
        (self.place.part, self.place.turned) = (part, turned);
        (sides, k): (&Sides, usize),
        )
        ))
        );
        *parts += 1;
        // (it is looked at again, under the binders of the cases; one of another kind is told by its own parts)
        // (what lies deep holds much of the stack, and its way is long to tell)
        [a, b, denial]: [Val; 3],
        [a, b]: [Val; 2],
        above: impl FnOnce(&mut Self, Cx, Pf) -> Res<Tm>,
        again
        all.extend(others);
        apart: impl FnOnce(&mut Self, Cx, Pf) -> Res<Tm>,
        body: impl FnOnce(&mut Self, Cx, Pf) -> Res<Tm>,
        call.toil(u64::from(k) / 64);
        cx: Cx,
        cx: Cx,
        cx: Cx,
        cx: Cx,
        done
        done
        done.map(|()| Plan::Record(labels, plans))
        equal: impl FnOnce(&mut Self, Cx, Pf) -> Res<Tm>,
        for (k, &label) in self.tc.m.terms.labels(labels).iter().enumerate() {
        goal: Val,
        goal: Val,
        goal: Val,
        got: &mut Vec<Pf>,
        if call.tc.m.terms.mentions(ty, 0, k) {
        if declared.is_some_and(|r| fields::private_field(self.tc, r).is_some()) {
        if k + 1 < sides.all.len() {
        if let Some(&known) = self.proved.get(&key) {
        if others.len() > 1 || all.is_empty() && others.is_empty() {
        if self.later.turns {
        if self.sides(head).is_none()
        if told_as_it && self.place.part.is_none() {
        left: &[(Stated, Val)],
        let ((way, plan), part, turned) = (sides.all[k], self.place.part, self.place.turned);
        let (above, up_to) = (self.case(cx, gt, above)?, self.case(cx, le, up_to)?);
        let (apart, ty) = (self.case(cx, denial, apart)?, self.arrow(cx, denial, goal));
        let (at, types, _) = self.tc.m.record_fields(head).expect("a record");
        let (at, types, labels) = self.tc.m.record_fields(head).expect("a record");
        let (data, around) = (self.tc.m.aux(head), self.place.sum);
        let (dom, _) = self.tc.term_pi(ty)?;
        let (gives, from) = (Gives::Fact(fact, proof), From::AtHand);
        let (inner, name) = (self.tc.m.assume(cx, ty).0, self.tc.m.name("h"));
        let (le, gt) = (self.order(a, b), self.order(next, a));
        let (mut all, mut others, mut dropped) = (Vec::new(), Vec::new(), false);
        let (mut plans, mut earlier, mut under, mut free) = (Vec::new(), Vec::new(), cx, true);
        let (mut terms, mut earlier) = (Vec::new(), Vec::new());
        let (mut todo, mut links) = (vec![(0, head)], vec![(self.kit.suc, 0)]);
        let (names, had) = (self.tc.m.terms.labels(labels), self.place.stand_ins.len());
        let (of, name) = (self.tc.m.eval_in(cx.env, ty), self.tc.m.name("k"));
        let (parts, from) = &mut self.place.parts;
        let (ty, plan) = self.plans.0[it].clone();
        let (way, names, stand_ins) = Default::default();
        let (zero, sort) = (self.tc.m.level_nat(0), self.tc.m.sort_of(cx.depth, head));
        let [a, b, goal] = [a, b, goal].map(|it| self.pf(Node::Val(it)));
        let [from, to] = [from, to].map(|it| self.tc.m.quote(cx, it));
        let [up_to, above] = [up_to, above].map(|it| self.pf(Node::Tm(it, cx.depth)));
        let absurd = self.kit.absurd;
        let again = self.look(
        let again = self.look_again(cx, self.plans.0[plan].0);
        let below = |[x, y]: [Val; 2]| {
        let body = self.either(inner, goal, [a, b], up_to, below([b, a]));
        let body = self.under(inner, name, |call| {
        let count = self.place.statement[1];
        let decided = all.len();
        let declared = fields::declared_record(self.tc.m, head);
        let done = again.and_then(|it| self.solved(cx, it));
        let done = work(self);
        let done = work(self);
        let done: Res = each(self);
        let fields = labels
        let first = match self.by_all_means(cx, says, ty) {
        let head = self.tc.m.force(ty);
        let heights = [self.way.len(), self.names.len(), self.stand_ins.len()];
        let how = How {
        let inner = self.tc.m.assume(cx, of).0;
        let it = self.arrow(cx, ty, self.kit.absurd);
        let it = self.by(K::LeCases, &[a, b, goal, up_to, above]);
        let it = self.innermost(inner);
        let key = (cx.env.list, ty);
        let labels = self.tc.m.terms.labels(labels).iter().zip(fields);
        let le = self.tc.m.closed(antt_values::Lenv::NONE, self.kit.le.1);
        let mut each = |call: &mut Self| {
        let mut rules = self.listed_lemmas().to_vec();
        let mut yes = |call: &mut Self, cx, proof| {
        let named = named_later(self, types);
        let named = named_later(self, types);
        let names = self.place.names.len() - (self.place.stand_ins.len() - had);
        let next = self.next(b);
        let no = |call: &mut Self, cx| call.side(cx, goal, sides, k + 1);
        let parts = (0, self.tc.steps());
        let plan = if let Some(it) = self.statement(cx, ty) {
        let plan = self.look(self.cx, self.goal, true)?;
        let Plan::Record(labels, fields) = self.plans.0[it].1.clone() else {
        let proof = first.map_err(|no| self.refusal(cx, ty, *no))?;
        let proof = self.case(cx, dom, |call, cx, _| {
        let shared = self.pf(Node::Tm(var, inner.depth));
        let Some((&(says, ty), rest)) = left.split_first() else {
        let to = self.tc.m.shift(to, 1);
        let told_as_it = !matches!(plan, Plan::Record(..) | Plan::Function(..));
        let up_to = |call: &mut Self, cx, p| {
        let var = self.tc.m.out().var(0);
        match *parts > PARTS && self.tc.steps() - *from > SHARE {
        match plan {
        match says {
        match self.attempt(cx, it.0, &[Hyp { gives, from }], how) {
        match self.plans.0[it].clone() {
        match self.plans.0[it].clone() {
        Ok(Plan::Sum(
        Ok(proof)
        Ok(self.injected(sides, way, done?))
        Ok(self.plans.0.len() - 1)
        Ok(self.tc.m.out().lam(name, Binder::Term, body))
        Ok(self.tc.m.out().let_in(name, ty, apart, body?))
        Ok(self.tc.mk(antt_values::Node::Rec(labels, &terms)))
        Ok(self.written(cx, it))
        proof
        proof.ok()
        rules.iter().any(|it| it.backward).then_some(())?;
        self.a_part()?;
        self.a_part()?;
        self.a_part()?;
        self.by_plan(cx, ty, plan)
        self.hand.binders.clear();
        self.hand.binders.pop();
        self.hand.binders.push(it);
        self.names.truncate(names);
        self.pf(Node::Rec(fields))
        self.place = Place {
        self.place.names.pop();
        self.place.names.pop();
        self.place.names.push(name);
        self.place.names.push(name);
        self.place.names.truncate(names);
        self.place.part.take_if(|_| k == sides.decided);
        self.place.stand_ins.truncate(had);
        self.place.statement = [0, self.place.statement[1]];
        self.place.statement[1] = count;
        self.place.way.pop();
        self.place.way.push(step);
        self.plans.0.clear();
        self.plans.0.push((ty, plan));
        self.proved.insert(key, proof);
        self.solved(self.cx, plan)
        self.stand_ins.truncate(stand_ins);
        self.tc.m.apps(le, [a, b])
        self.tc.m.con_value(self.kit.suc, &[n])
        self.tc.m.deeper();
        self.tc.m.deeper();
        self.tc.m.deeper();
        self.tc.m.deeper();
        self.tc.m.deeper();
        self.tc.m.deeper();
        self.tc.m.eval_in(cx.env, it)
        self.tc.m.out().pi(Name(0), from, to)
        self.toil((self.place.way.len() + self.place.names.len()) as u64 / 64);
        self.turned_backward(cx, &rules, ty)
        self.way.truncate(way);
        ty: Val,
        up_to: impl FnOnce(&mut Self, Cx, Pf) -> Res<Tm>,
        while let Some((way, side)) = todo.pop() {
        while link != 0 {
        whole.then_some(())?;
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
        } else if let Some((rule, premise)) = self.backward(cx, ty, whole) {
        } else {
        });
        })?;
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
    ) -> Res<Tm> {
    ) -> Res<Tm> {
    ) -> Res<Tm> {
    ) -> Res<Tm> {
    /// `whole`: no rule has made it, so rules may turn it, and it may be of any kind.
    /// `work` under one more variable, which is at hand.
    /// `λ h. body`, where `h` has this type and is at hand.
    /// A field that names an earlier one is looked at with variables for the proofs.
    /// A statement, or a structural record of such in which no field names another.
    /// All but the stacks, and their heights.
    /// By `a ≡ b` or its denial, whose type is given. The case of the denial is written once, and serves on both sides of `b`.
    /// By `a ≤ b` or `b < a`.
    /// Each a constructor, and the link around it; 0 is the goal.
    /// Each field; none from the first that names an earlier one.
    /// how many parts were met, and the steps at the first
    /// If a lemma's premise was left unproved, what the goal denies may prove it.
    /// its number among the statements, and how many there are
    /// Nested sums of one data type are one list of sides.
    /// of the variables that were bound since the call's context
    /// One pass over the whole goal.
    /// the context under the binder
    /// the data type of the sum in which it lies: one of another type is not read there
    /// The goal from side `k` on. The last is proved under what the failing of the others has left.
    /// The part, and what a rule has turned it into. A statement that is proved for it is told as the part.
    /// the rule, and its premise
    /// The statements of side `k` that are left are decided in turn; `got` proves those before.
    /// the variables that stand for proofs of earlier fields: each context, with the way to the field
    /// Those that are decided, then one of another kind: the link that leads to it, and the part.
    /// What follows from one fact by its form.
    all: Vec<(usize, Id)>,
    decided: usize,
    dropped: bool,
    Field(Name),
    fn a_part(&mut self) -> Res {
    fn along<T>(&mut self, step: Step, work: impl FnOnce(&mut Self) -> T) -> T {
    fn arrow(&mut self, cx: Cx, from: Val, to: Val) -> Tm {
    fn backward(&mut self, cx: Cx, ty: Val, whole: bool) -> Option<(Pf, Val)> {
    fn built(&mut self, it: Id, proofs: &mut std::slice::Iter<Pf>) -> Pf {
    fn by_plan(&mut self, cx: Cx, ty: Val, plan: Plan) -> Res<Tm> {
    fn by_what_it_denies(&mut self, cx: Cx, says: Stated, ty: Val, no: &Refusal) -> Option<Tm> {
    fn case(
    fn decide(
    fn denial(&mut self, cx: Cx, ty: Val) -> Val {
    fn either(
    fn equal_or_apart(
    fn fields(&mut self, cx: Cx, (ty, head): (Val, Val), whole: bool) -> Res<Plan> {
    fn injected(&mut self, sides: &Sides, mut link: usize, mut proof: Tm) -> Tm {
    fn is_decided(&mut self, it: Id) -> bool {
    fn leaves(&mut self, it: Id, all: &mut Vec<(Stated, Val)>) {
    fn look(&mut self, cx: Cx, ty: Val, whole: bool) -> Res<Id> {
    fn look_again(&mut self, cx: Cx, ty: Val) -> Res<Id> {
    fn next(&mut self, n: Val) -> Val {
    fn order(&mut self, a: Val, b: Val) -> Val {
    fn out_of_one(&mut self, cx: Cx, it: (Stated, Val), (fact, proof): (Stated, Pf)) -> Res<Pf> {
    fn record(&mut self, cx: Cx, ty: Val, labels: Labels, plans: &[Id]) -> Res<Tm> {
    fn side(&mut self, cx: Cx, goal: Val, sides: &Sides, k: usize) -> Res<Tm> {
    fn sides_of(&mut self, cx: Cx, ty: Val, head: Val) -> Res<Plan> {
    fn solved(&mut self, cx: Cx, it: Id) -> Res<Tm> {
    fn stated(&mut self, cx: Cx, says: Stated, ty: Val) -> Res<Tm> {
    fn under<T>(&mut self, inner: Cx, name: Name, work: impl FnOnce(&mut Self) -> T) -> T {
    for (&ty, k) in types.iter().zip(0..) {
    Function(Name, Cx, Id),
    let mut named = vec![false; types.len()];
    links: Vec<(ConId, usize)>,
    named
    parts: (u32, u64),
    pub fn back_to(&mut self, (was, [way, names, stand_ins]): (Place, [usize; 3])) {
    pub fn mark(&self) -> (Place, [usize; 3]) {
    pub fn pass(&mut self) -> Res<Tm> {
    pub names: Vec<Name>,
    pub part: Option<(Cx, Val)>,
    pub stand_ins: Vec<(Cx, Vec<Step>)>,
    pub statement: [usize; 2],
    pub turned: Option<Val>,
    pub way: Vec<Step>,
    Record(Labels, Vec<Id>),
    Stated(Stated),
    Sum(std::rc::Rc<Sides>),
    sum: Option<u32>,
    Turned(Pf, Id),
    Under(Cx),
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
#[derive(Clone)]
#[derive(Clone, Copy)]
#[derive(Default)]
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The parts of a goal. All are looked at before any is solved.
/// A part with its type, by its place among the plans.
/// A step of the way from a proof of the goal to a part.
/// Of each field, whether the type of a later one names it.
/// Past so many parts a goal has [`SHARE`] steps.
/// Where the part in hand lies.
enum Plan {
fn named_later(call: &mut Call, types: &[Tm]) -> Vec<bool> {
impl Call<'_, '_, '_> {
impl Place {
pub const PARTS: u32 = 64;
pub enum Step {
pub struct Place {
pub struct Plans(Vec<(Val, Plan)>);
struct Sides {
type Id = usize;
use antt_values::{Binder, ConId, Cx, Labels, Name, Sort, Tm, Val, View};
use crate::fields;
use crate::Res;
use super::kit::K;
use super::means::Refusal;
use super::proof::{Node, Pf};
use super::read::Stated;
use super::solve::{Came, From, Gives, How, Hyp};
use super::{Call, SHARE, told};
}
}
}
}
}
}
}
