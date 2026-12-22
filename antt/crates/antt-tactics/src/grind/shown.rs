






































                            && !self.has_a_lemma(it)
                            && !self.has_computed(it)
                            && self.recurs(it)
                        && self.is_plain(ty) => {}
                        let [a, b] = [0, 1].map(|k| self.value(self.kid(n, k)));
                        return false;
                        self.value(n) != self.times(&a, &b)
                        || matches!(self.head(it), Head::Elim(_))
                    !inner.contains(&n) && args.iter().any(|&it| code(self, it))
                    && let Some(value) = self.at_the_values(it, self.shown(n))
                    && ty.tag() == Tag::Data
                    *side = self.spelled(n);
                    _ => !self.has_computed(n) && !self.has_a_lemma(n),
                    _ if self.summands(n).is_some() || self.is_compare(n) => false,
                    continue;
                    front.push((n, pair(self.shown_term(n), value, (INNER, true))));
                    if let ty = self.type_of(a)
                    if self.tc.m.named_later(fields).contains(&true) || todo.len() > 64 {
                    inner.insert(self.kid(n, 0));
                    let args = self.spine(n).1;
                    let fields = self.tc.m.tele(ty, FIELDS);
                    let it = self.spine(n).0;
                    let n = self.read(*side, of);
                    let parts = self.kids(n).to_vec().into_iter();
                    let parts = Vec::from_iter(parts.map(|it| self.spelled(it)));
                    matches!(self.head(it), Head::Unknown(_))
                    sealed.extend(self.tc.is_sealed(d).then_some(d));
                    self.rebuilt(n, &parts)
                    self.tc.m.terms.var(t).map(|ix| self.call.cx.depth - 1 - ix)
                    self.type_head(n)
                    size += u32::from(m.terms.weight(m.text_in(v)));
                    Some(K::Mul) => {
                    Some(K::Sub | K::Min | K::Max | K::Div | K::Mod) => false,
                    todo.extend(self.each_entry(ty, FIELDS));
                    todo.extend(self.kids(n));
                    true
                    }
                    }
                && !all.contains(&d)
                && all.len() < 64
                && self.tc.is_sealed(d)
                (false, true) => INNER + 1,
                (From::List(_), &Pf::Tm(t)) => {
                (From::Reach(level) | From::Large(level), _) => Some(level),
                (true, true) => INNER,
                .filter(|&&n| !matches!(self.head(n), Head::Op(_)))
                .flat_map(|&n| self.kids(n).to_vec()),
                .is_some_and(|it| self.was_taken(it));
                .iter()
                .lemma_of(Source::AtHand(fact.by))
                _ => false,
                _ => false,
                _ => INNER + 2,
                _ => None,
                _ => return false,
                _ => return Some(it),
                _ => {
                _ if !met.insert(ty) => {}
                _ if !seen.insert(it) => {}
                _ if met.contains(&term) && !inner.contains(&term) => LONG.saturating_sub(size),
                _ if self.kids(n).is_empty() => self.node(n).val,
                all.extend(clipped_if_shown(self.shown_term(n)));
                all.push((level, fact.says, t));
                all.push(d);
                both[usize::from(self.was_taken(lemma))].push(Part::Text(text));
                break;
                continue;
                continue;
                continue;
                continue;
                continue;
                continue;
                continue;
                continue;
                continue;
                d == self.kit.nat.0 || self.tc.m.data(d).info().plain && !self.is_recursive(a)
                false => v,
                few.extend(clipped_if_shown(self.as_shown(v)));
                head = self.kid(head, 0);
                Head::App => {
                Head::Code(..) => shown,
                Head::Const(d, _) => {
                Head::Elim(_) if self.size_shown(shown, CALL).0 <= CALL => shown,
                Head::Elim(_) | Head::App => {
                Head::Elim(_) | Head::App | Head::Unknown(_) if applied.contains(&n) => false,
                Head::Op(_) => match self.operation(n) {
                Head::Unknown(_) | Head::Unread(_) => true,
                Head::Unknown(_) | Head::Unread(_) => true,
                Head::Var(l, _) => self.tc.has_a_value_to_come(l),
                if m.is_closure(v) {
                if matches!(self.head(n), Head::Op(_) | Head::Suc) {
                if self.lies_in(*side, of) {
                if self.says(says) == Says::Data
                let (outer, ty) = (self.tc.m.outer(cx, l), self.tc.m.type_at(cx, l));
                let named = matches!(self.head(n), Head::Var(..) | Head::Proj(_));
                let says = self.stated(ty);
                let ty = if named && !had.contains(&n) {
                matches!(s.head(n), Head::Code(Code::Lam | Code::Pi | Code::RecTy, _))
                more += 1;
                None => more += 1,
                None => Some(self.as_shown(told)),
                outer.extend(self.may_have_a_row(n).then_some(n));
                Says::Each | Says::Implies(..) | Says::Sum => todo.extend(self.inner(it)),
                Says::Eq(a, _)
                Says::Le(..) | Says::Empty | Says::Data => {}
                Says::Opaque if self.former(it).stuck() => {}
                Says::Sum if self.sides(it).iter().any(Option::is_none) => return Some(it),
                Some(it) => self.at_the_values(it, self.shown(term)),
                Some(value) => all.push(pair(self.shown_term(term), value, (rank, kept))),
                todo.extend(m.parts(v).from(m.has_lenv(v).into()).iter());
                true => m.open(v),
                ty != Val::NONE && self.tc.reading(outer, ty).is_some()
                View::Data(d, ..) if self.tc.m.data(d).info().plain => {}
                View::Record(..) | View::RecTy(..) => {
                View::Var(_) => {}
                {
                || !self.tc.written.contains(&level)
                || level >= cx.depth
                || self.tc.m.entry_at(cx, level) != Entry::Var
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
                } else {
                },
                };
            && (self.home().depth..cx.depth).all(|l| {
            && self.size_shown(ty, CALL).0 > CALL
            ("binders", binders),
            ("part", Part::Tm(self.tc.cx, t)),
            (self.says(goal.part), self.view(ty))
            .all(|&t| terms.all_free(t).iter().all(given))
            .can_be_shown(cx, v)
            .collect()
            .filter(|&it| matches!(self.head(it), Head::Con(_) | Head::Lit(_)))?;
            .flatten();
            .form(n)
            .map(each)
            .then(|| self.tc.reading(cx, v))
            .then_some(())?;
            1
            2
            _ => true,
            _ => u32::MAX,
            _ => vec![self.type_term(it)],
            all.extend(beyond.then_some(self.shown(n)));
            all.extend(it.filter(|it| !all.contains(it)));
            all.splice(0..0, front.into_iter().map(|it| it.1));
            code |= v.tag() == Tag::Lam;
            for n in self.all_within(&tops) {
            for side in args.iter_mut().rev().take(2) {
            front.sort_by_key(|it| it.0);
            had.insert(term);
            head => head,
            Head::Elim(_) => self.head(self.kid(n, 1)),
            Head::Var(l, _) => l,
            if !(self.may_have_a_row(term) && self.may_be_written(term)) {
            if !listed.iter().any(applied) && !all.iter().any(|it: &(u32, _, _)| it.1 == fact.says)
            if !self.was_applied(lemma) {
            if all.len() == ROWS {
            if all.len() >= most {
            if few.len() < FEW && self.size_shown(v, LONG).0 <= LONG {
            if let Head::Const(d, _) = self.head(n)
            if met.insert(n) {
            if taken
            if unknown && self.size_shown(spelled, LONG).0 <= LONG {
            if v.tag() > Tag::Lit && v.tag() != Tag::Var {
            let (mut args, of) = (args.to_vec(), self.type_of(a));
            let (mut head, shown) = (n, self.shown(n));
            let (outer, dom) = (self.tc.m.outer(cx, l), self.tc.m.type_at(cx, l));
            let (size, code) = self.size_shown(spelled, LONG);
            let (Some(text), true, false) = (it.text, it.bare, it.by_a_set) else {
            let applied = |&it| matches!(terms.node(it), Node::App(..)) && terms.head_of(it) == t;
            let beyond = match self.head(n) {
            let code = |s: &Self, n| {
            let dom = quoted(self.tc.m, outer, dom, Val::NONE)?;
            let it = (self.statement_beyond(it).filter(|_| !opened)).map(|it| self.ty(it));
            let kept = rank < INNER || short && (checked.is_some() || told.tag() == Tag::Nat);
            let level = match (fact.from, &self.proofs.row(fact.by).is) {
            let mut front = Vec::new();
            let name = (self.var_of_level(l)).map_or(Name(0), |it| self.proofs.var(it).name);
            let name = (self.var_of_level(l).map(|it| self.proofs.var(it).name)).or_else(own);
            let opened = self.says(it) == Says::Record && it != goal.part;
            let own = || self.tc.names.get(l as usize).copied();
            let rank = match (of_the_goal.contains(&term), short) {
            let short = size <= SHORT && !code;
            let Some(lemma) = self.lemma_of(Source::List(k)) else {
            let Some(level) = level.filter(|_| self.is_general(fact.says)) else {
            let Some(t) = quoted(self.tc.m, cx, v, Val::NONE) else {
            let Some(told) = self.told_of(term) else {
            let Some(v) = self.value_at_hand(fact.by) else {
            let spelled = self.spelled(n);
            let spelled = self.spelled(term);
            let taken = self
            let terms = self.tc.m.terms;
            let tops = self.terms_of(goal.part);
            let ty = self.force(ty);
            let unknown = match self.head(n) {
            let v = match v.tag() == Tag::Cell && !m.is_put_off(v) {
            let value = match checked {
            let value = self.told_value(n)?;
            match self.head(head) {
            match self.says(it) {
            match self.view(ty) {
            match value {
            name.filter(|&it| it != Name(0)).unwrap_or(x)
            outer
            return Some(self.tc.numeral_value(&value));
            return Vec::new();
            rows.extend((size <= LONG).then_some(Row { term, rank, short }));
            Says::Le(a, b) | Says::Eq(a, b) => vec![b, a],
            self.head(n),
            self.toil(1);
            self.toil(1);
            self.toil(1);
            size += 1;
            t = self.tc.m.out().pi(name, dom, t);
            ty = self.tc.m.call_value(d, lv, &args);
            Var(..) | Const(..) | App | Op(_) | Proj(_) | Elim(_) | Unknown(_)
            View::Data(d, ..) => {
            View::Pi(..) | View::Type(_) => false,
            while matches!(self.head(head), Head::App | Head::Proj(_)) {
            {
            {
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
            })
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
            };
            };
            };
        ("kept", Part::Flag(kept)),
        ("rank", rank),
        ("term", term),
        ("value", value),
        ([t, ty].iter())
        (all, more)
        (all, sealed)
        (all.iter()).any(|it| self.is_general(it.says))
        (levels.iter().filter(|&&l| l < cx.depth))
        (self.kids(n).iter().take(waits)).all(|&it| self.form(it).is_some())
        (self.size_shown(ty, LONG).0 <= LONG).then_some(())?;
        (self.tc.m.terms.loose(t) == 0).then_some(Part::Tm(self.home(), t))
        (size, code)
        ) && self.summands(n).is_none()
        );
        // (the types of all these binders are shown with it)
        ]))
        all
        all
        all.extend(self.equal.seen.iter().filter(|n| !first.contains(n)));
        all.into_iter().map(|d| Part::Ref(d.0)).collect()
        all.retain(|&n| self.is_seen(n));
        all.sort_by_key(|it| it.0);
        both.map(|all| all.into_iter().take(FEW).collect())
        calls.any(|&it| self.applied_in(it) == self.applied_in(n))
        few
        for &v in all {
        for (it, k) in self.call.list.iter().zip(0..) {
        for fact in self.facts.all.so_far() {
        for it in [goal.part].into_iter().chain(facts) {
        for l in (from..to).rev() {
        for n in (0..self.terms.len() as u32).map(N) {
        for n in seen {
        for n in self.in_sight(goal) {
        for Row { term, rank, short } in self.rows(goal) {
        for term in self.equal.seen.so_far() {
        if let (Says::Le(a, _) | Says::Eq(a, _), View::Call(d, lv, args)) =
        if let Some(it) = checked {
        if self.is_a_number(n) {
        kept!(self.spellings, n, {
        let (cx, mut all) = (self.home(), Vec::new());
        let (cx, ty) = (self.cx, self.tc.own_type(v)?);
        let (from, x) = (self.tc.cx.depth, self.tc.m.name("x"));
        let (m, mut todo, mut size, mut code) = (&mut *self.tc.m, vec![v], 0, false);
        let (mut all, mut more, mut had) = (Vec::new(), 0, Set::default());
        let (mut all, mut sealed, seen) = (Vec::new(), Vec::new(), self.in_sight(goal));
        let (mut outer, mut todo, mut met) = (Vec::new(), tops.clone(), Set::default());
        let (mut todo, mut met) = (vec![ty], Set::default());
        let (mut todo, mut seen) = (vec![it], Set::default());
        let (shown, ty) = (self.spelled(form), self.type_of(n));
        let [a, b] = [a, b].map(|n| self.shown_term(n));
        let [v, ty] = [t, ty].map(|t| self.tc.m.eval_in(at, t));
        let all = self.facts.all.so_far();
        let applied = seen.iter().filter(|&&n| self.head(n) == Head::App);
        let applied = Set::from_iter(applied.map(|&n| self.kid(n, 0)));
        let at = (self.tc.m).push_all(Scope::empty(cx.env.lv), values.iter().copied());
        let binder = (v.tag() == Tag::Var).then(|| self.tc.m.binder_of(v))?;
        let binders = Part::Number((to - from).into());
        let cx = self.home();
        let cx = self.tc.m.outer(self.cx, to);
        let cx = self.tc.m.outer(self.cx, to);
        let depth = self.call.cx.depth.min(self.tc.names.len() as u32);
        let each = |&l| clipped(Part::Tm(cx, self.tc.var(cx, l)));
        let facts = Vec::from_iter(self.facts.all.iter().map(|it| it.says));
        let first = Set::from_iter(all.iter().copied());
        let form = self
        let from = self.tc.cx.depth;
        let given = |x: &u32| values[(cx.depth - 1 - x) as usize] != Val::NONE;
        let inner = Set::from_iter(self.all_within(&inner));
        let inner = Vec::from_iter(
        let level = |n| match self.head(n) {
        let listed = (self.all_lemmas().iter()).filter(|it| matches!(it.of, Source::List(_)));
        let listed = Vec::from_iter(self.call.list.iter().map(|it| it.function.term));
        let mut all = self.all_within(&tops);
        let mut all = Vec::new();
        let mut all = Vec::new();
        let mut both = [Vec::new(), Vec::new()];
        let mut calls = listed.flat_map(|it| &it.keys).flat_map(|it| &it.calls);
        let mut few = Vec::new();
        let mut inner = Set::default();
        let mut rows = Vec::new();
        let mut t = quoted(self.tc.m, cx, ty, Val::NONE)?;
        let mut ty = self.tc.m.open(ty);
        let mut values = it.values.clone();
        let n = self.spine(n).0;
        let name = |l| {
        let named = self.bound_in(self.node(n).val);
        let names = Vec::from_iter((from..to).map(name));
        let of_the_goal = Set::from_iter(self.all_within(&tops));
        let Says::Eq(a, b) = self.says(goal.part) else {
        let t = quoted(self.tc.m, cx, v, Val::NONE)?;
        let t = self
        let t = self.tc.normal_within(20_000, cx, (v, ty), true)?;
        let terms = self.tc.m.terms;
        let to = (self.tc.m.reach(ty, &mut Default::default())).clamp(from, self.cx.depth);
        let to = self.tc.m.reach(v, &mut Default::default());
        let to = to.clamp(self.call.cx.depth, self.cx.depth);
        let told = match self.view(ty) {
        let told = told || [&a, &b].iter().any(|it| matches!(it, Part::Word(_)));
        let tops = self.terms_of(goal.part);
        let tops = self.terms_of(goal.part);
        let ty = quoted(self.tc.m, cx, ty, Val::NONE)?;
        let ty = self.ty(goal.part);
        let ty = self.ty(goal.part);
        let ty = self.type_head(a);
        let v = self.spelled(n);
        let v = self.tc.m.at_level(self.cx.env, l);
        let waits = if let Head::Elim(_) = self.head(n) {
        match self.head(n) {
        match self.says(it) {
        matches!(
        None
        rows
        rows.sort_by_key(|it| (it.rank, level(it.term), it.term));
        self.as_shown(ty)
        self.as_shown(v)
        self.descend();
        self.node(n).chain == 0 && named.iter().all(|x| self.way.bound.contains(x))
        self.proofs.var_at.get(&(l, binder)).copied()
        self.says(it) == Says::ForAll && self.is_a_statement(it).unwrap_or(true)
        self.tc.m.outer(self.call.cx, depth)
        self.tc.reading(cx, v).is_some()
        self.toil(u64::from(size.min(most)) / 8);
        Some(Part::Row(vec![
        Some(self.tc.m.typed(shown, ty))
        t.map_or(Part::Word("…"), |t| Part::TmUnder(cx, t, names.into()))
        true
        use Head::*;
        values.resize(cx.depth as usize, Val::NONE);
        Vec::from_iter((!told).then(|| Part::Form("TermAt", vec![("term", a), ("value", b)])))
        Vec::from_iter(all.into_iter().take(FEW).map(|it| Part::Tm(cx, it.2)))
        while let Some(it) = todo.pop().filter(|_| seen.len() < 2_000) {
        while let Some(n) = todo.pop() {
        while let Some(ty) = todo.pop() {
        while let Some(v) = todo.pop().filter(|_| size <= most) {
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
        } else {
        })
        };
        };
        };
        };
        };
    (!matches!(it, Part::Word(_))).then(|| clipped(it))
    /// A listed lemma has a call of the same function for a key.
    /// A match that waits is shown as the call that the text wrote, if that is short; any other term as it has computed.
    /// A type variable, data with no index or path, or a record of such whose fields name no earlier one.
    /// All that is outside the fragment of `grind_qf`.
    /// How many nodes it has as it is written, counted up to just past `most`, and whether it holds a function.
    /// Hypotheses with variables, or fields of such, that had no instance.
    /// It is stuck, so that a value says something of it.
    /// It speaks of all values of a variable: a family of types, or a function into data, does not.
    /// No chain of instances leads to it, and it names nothing that a case has bound.
    /// The bare names of the list of which no instance was taken, and those whose instances were never concluded.
    /// The context in which the text has made its call, which a tactic that asks under binders has extended.
    /// The equation that the goal asks for, if the values do not tell whether it holds.
    /// The head of a call, or the cases of a match.
    /// The part of the goal, closed over the binders that the search has entered.
    /// The part of the goal; if it is long, with the sides computed.
    /// The sealed names among the terms that were read, in the order met.
    /// The sides of an order or an equation, or the type itself.
    /// The statement, or the part of it, that `grind_qf` does not decide.
    /// The terms in sight, the goal's first.
    /// The terms of the text that are in sight, in the order in which their values are told.
    /// The value has a term, and so has the type of each binder past those of the text, under the binders before it.
    /// The value in as much of the context as it needs, under the names of the binders.
    /// The value that the case tells of the term.
    /// The values, and how many more terms have one.
    /// The variables of these levels.
    /// Up to `most` terms of whose meaning the values know nothing, and the sealed names among them.
    /// What it waits for has come to a form.
    /// What the term computes to at these values, if that is closed.
    ])
    fn applied_in(&self, n: N) -> Head {
    fn at_the_values(&mut self, it: &Checked, v: Val) -> Option<Part> {
    fn has_a_lemma(&self, n: N) -> bool {
    fn has_computed(&self, n: N) -> bool {
    fn home(&self) -> Cx {
    fn in_sight(&mut self, goal: Goal) -> Vec<N> {
    fn is_general(&mut self, it: St) -> bool {
    fn is_plain(&mut self, ty: Val) -> bool {
    fn may_be_written(&mut self, n: N) -> bool {
    fn may_have_a_row(&self, n: N) -> bool {
    fn rows(&mut self, goal: Goal) -> Vec<Row> {
    fn shown_term(&mut self, n: N) -> Part {
    fn size_shown(&mut self, v: Val, most: u32) -> (u32, bool) {
    fn spelled(&mut self, n: N) -> Val {
    fn statement_beyond(&mut self, it: St) -> Option<St> {
    fn told_of(&mut self, n: N) -> Option<Val> {
    fn var_of_level(&self, l: u32) -> Option<super::proof::V> {
    let rank = Part::Number(rank.into());
    Part::Clipped(it.into(), BYTES)
    Part::Row(vec![
    pub fn as_shown(&mut self, v: Val) -> Part {
    pub fn beyond_the_fragment(&mut self, goal: Goal) -> Vec<Val> {
    pub fn can_be_shown(&mut self, cx: Cx, v: Val) -> bool {
    pub fn equations_left(&mut self, goal: Goal) -> Vec<Part> {
    pub fn few_shown(&mut self, all: &[Val]) -> Vec<Part> {
    pub fn has_a_general_fact(&mut self) -> bool {
    pub fn idle_names(&self) -> [Vec<Part>; 2] {
    pub fn not_looked_into(&mut self, goal: Goal, most: usize) -> (Vec<Part>, Vec<DefId>) {
    pub fn not_taken(&mut self) -> Vec<Part> {
    pub fn part_closed(&mut self, goal: Goal) -> Option<Part> {
    pub fn part_shown(&mut self, goal: Goal) -> Part {
    pub fn sealed_names(&mut self) -> Vec<Part> {
    pub fn terms_of(&mut self, it: St) -> Vec<N> {
    pub fn values_shown(&mut self, goal: Goal, checked: Option<&Checked>) -> (Vec<Part>, usize) {
    pub fn variables_shown(&mut self, levels: &[u32]) -> Vec<Part> {
    rank: u32,
    short: bool,
    term: N,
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
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What a refusal shows of the case that was left open.
/// A call that stands for a match is shown up to so many nodes.
/// A term above `LONG` nodes is left out, one up to `SHORT` counts as short, and so many bytes of a term are shown.
/// A term that cannot be shown is left out of a list.
/// A term with the place that its value has among the others.
/// How many values are handed over, and how many terms that were not looked into.
/// The rank after those of the goal's outermost terms.
const BYTES: u32 = 400;
const CALL: u32 = 60;
const INNER: u32 = LONG + 1;
const LONG: u32 = 300;
const ROWS: usize = 24;
const SHORT: u32 = 24;
fn clipped(it: Part) -> Part {
fn clipped_if_shown(it: Part) -> Option<Part> {
fn pair(term: Part, value: Part, (rank, kept): (u32, bool)) -> Part {
impl Search<'_, '_, '_> {
pub const FEW: usize = 3;
struct Row {
use antt_values::cube::FIELDS;
use antt_values::{Cx, DefId, Entry, Name, Node, Scope, Set, Tag, Val, View};
use crate::no::Part;
use crate::omega::kit::{K, Numerals};
use super::check::Checked;
use super::facts::From;
use super::keys::Source;
use super::proof::Pf;
use super::read::quoted;
use super::says::{Says, St};
use super::search::Goal;
use super::Search;
use super::terms::{Code, Head, N};
use super::trail::kept;
}
}
}
}
}
