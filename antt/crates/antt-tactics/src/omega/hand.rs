







































                        .or_else(|| (self.what_is(cx, ty) == Is::Record).then_some(ty))
                    && let Some(ty) = (self.free_of(cx, ty, case.filter(|_| names_one)))
                    .chain(facts)
                    .map(|gives| Hyp { gives, from }),
                    0
                    false => all.push(Hyp { gives, from }),
                    had
                    in_brackets: Vec::new(),
                    let proof = self.projected(it.proof, label);
                    levels: Vec::new(),
                    self.collect(cx, rules, (Given { proof, value, ty }, case), all, left);
                    term: self.written(cx, given.proof),
                    true => left_out += 1,
                    ty: given.ty,
                && !self.is_open(cx, [ty; 2])
                && (!self.is_open(cx, [value; 2]) || self.statement(cx, ty).is_some())
                && con.dims == 0
                && ty != Val::NONE
                &mut gives,
                (Given { proof, value, ty }, case),
                _ => None,
                all.push(self.item(cx, Given { proof, value, ty }, From::AtHand, None));
                continue;
                cx,
                earlier.push(value);
                found.extend(self.sum_of(id).map(Gives::Sum));
                if !hidden
                Is::Stated(says) => Some(Gives::Fact(says, it.given.proof)),
                last = Some(k);
                last.and_then(|k| self.turned_from(cx, &rules, k + 1, given))
                left,
                left[1] = if sides.is_none() && left[1] > 0 {
                left[1] = less;
                left_out += 1;
                let (cx, given) = (it.cx, it.given);
                let (on, ty) = (it.proof, head);
                let function = Function {
                let hidden = declared.is_some_and(|r| self.tc.field_hidden(r, k));
                let names_one = bound || self.tc.m.terms.mentions(ty, 0, k);
                let proof = self.pf(Node::Tm(var, cx.depth));
                let ty = self.tc.m.eval_with(at, &earlier, ty);
                let value = self.tc.m.proj(it.value, label);
                let var = self.tc.var(cx, l);
                looked += 1;
                match all.len() as u64 == most {
                more.extend(gives.into_iter().map(|gives| Hyp { gives, from }));
                None
                own.into_iter()
                rules,
                self.hand.items[id].lemma = Some(self.lemma(cx, function, true));
                Some(Rc::new(Sum { on, ty, sides }))
                {
                }
                }
                } else {
                };
                };
            && both.iter().any(|&it| unknown(self.tc, cx, it).is_some())
            && let Some((_, made)) = self.turned_forward(cx, rules, 0, it)
            && let Some(ty) = self.free_of(cx, made.ty, case)
            (!gives.is_empty()).then_some((name, gives))
            (all.cut, all.not_entered) = (its.cut, its.not_entered);
            (it.asked, it.turned) = (true, turned.map(|(k, gives)| (k, gives.into())));
            (sides, _) => {
            (Some(sides), Some(less)) => {
            );
            );
            .count()
            .fields
            .filter(unread)
            .filter(|&&it| self.hand.items[it].root == id);
            .filter(|_| rules.iter().any(|it| it.forward))
            .for_each(|it| (it.sum, it.asked, it.turned) = (None, false, None));
            .into_iter()
            .iter()
            .then(|| [0, 1].map(|k| (ConId(data.first_con.0 + k), args.get(k as usize))))
            // (a listed record is read by its fields at once, as if they were listed; its term may hold a hole)
            // (of a statement only the type counts)
            // (one that says nothing takes no room; one that has too many cases leaves none, so that those around it are not read)
            _ => Is::Other,
            all.extend(
            all.extend(self.hand.items[id].lemma.clone().flatten());
            all.extend(self.sum(cx, rules, (it, case), left).map(Gives::Sum));
            any |= turned.is_some();
            asked: false,
            call.collect(
            cx,
            false => fields::all_of(self.tc, cx.depth, &values),
            fields.push(self.item(cx, Given { proof, value, ty }, from, Some(root)));
            for ((&ty, &label), k) in types.iter().zip(self.tc.m.terms.labels(labels)).zip(0..) {
            for gives in found {
            from,
            given,
            if a_term
            if it.is == Is::Function && it.lemma.is_none() {
            if it.is == Is::Sum && looked == looks {
            if self.is_open(cx, [it.ty, if written { it.ty } else { it.value }]) {
            is,
            lemma: None,
            let ((name, proof), value, mut gives) = (call.own(), call.tc.rigid(ty).1, Vec::new());
            let (at, types, labels) = self.tc.m.record_fields(head).expect("a record");
            let (cx, given) = (self.hand.items[id].cx, self.hand.items[id].given);
            let (cx, given) = (self.hand.items[id].cx, self.hand.items[id].given);
            let (cx, given, from) = (it.cx, it.given, it.from);
            let (ty, value) = (m.type_at(cx, l), m.value_at(cx, l));
            let (value, ty) = (it.value, it.ty);
            let a_term = matches!(m.entry_at(cx, l), Entry::Var | Entry::Let);
            let con = &data.cons[k as usize];
            let declared = fields::declared_record(self.tc.m, head);
            let facts = turned.filter(|it| matches!(it, Gives::Fact(..)));
            let from = if listed { From::AtHand } else { From::Field };
            let from = it.from;
            let from = it.from;
            let from = self.hand.items[root].given.proof;
            let head = self.tc.m.force(it.ty);
            let it = &mut self.hand.items[id];
            let it = &self.hand.items[id];
            let it = &self.hand.items[id];
            let it = &self.hand.items[id];
            let it = self.sum(cx, &rules, (given, None), &mut left);
            let listed = self.hand.listed.contains(&root);
            let m = &mut *self.tc.m;
            let mut earlier = Vec::new();
            let mut found = Vec::from_iter(turned.filter(|it| matches!(it, Gives::Sum(_))));
            let mut last = it.turned.as_ref().map(|it| it.0);
            let mut left = [PARTS, CASES - 1];
            let own = match it.is {
            let proof = (found.path(it).into_iter()).fold(from, |of, f| self.projected(of, f));
            let root = key.0[it.root];
            let rules = self.listed_lemmas();
            let turned = it.turned.iter().flat_map(|it| it.1.iter().cloned());
            let turned = it.turned.iter().flat_map(|it| it.1.iter().cloned());
            let turned = self.turned_from(cx, &rules, 0, given);
            let written = listed && !self.for_search;
            matches!(*con.fields, [Field::Ext(t)] if self.tc.m.terms.var(t) == Some(1 - k))
            return all.push(Gives::Fact(says, it.proof));
            return false;
            return Is::Number;
            return Is::Stated(it);
            return known.clone();
            return known.clone();
            return known;
            return None;
            return Some(ty);
            return;
            return;
            return;
            root: root.unwrap_or(id),
            self.collect(cx, &[], (Given { ty, ..made }, case), all, left);
            self.hand.items[id].sum = Some(it);
            sum: None,
            true => fields::of(self.tc, cx.depth, &values),
            turned: None,
            View::Data(..) if self.sides(head).is_some() => Is::Sum,
            View::Data(d, ..) if d == self.kit.nat.0 => Is::Number,
            View::Pi(..) if self.tc.term_pi(head).is_some() => Is::Function,
            View::RecTy(..) | View::Record(..) => Is::Record,
            while let Some((k, gives)) =
            {
            {
            |it: &Item| (it.lemma.iter().flatten()).any(|it| it.at_atoms && !it.to_be_turned);
            |v: &Val| (self.hand.listed.iter()).any(|&it| self.hand.items[it].given.value == *v);
            }
            }
            }
            }
            }
            }
            }
            }
            }
            } else if it.is == Is::Sum {
            };
        &mut self,
        &mut self,
        &mut self,
        (!all.is_empty()).then_some(all)
        (all, left_out)
        (all.large).extend(its.large.iter().filter(|v| !listed(v)));
        (args.len() == 2).then_some(())?;
        (it, case): (Given, Option<u32>),
        (it, case): (Given, Option<u32>),
        (plain && takes(0) && takes(1))
        (self.hand.items.iter_mut())
        (self.hand.reach.iter().flat_map(|it| it.iter()))
        // (a record whose type names the binder of a case may have fields whose types do not)
        all
        all
        all.iter().any(|&it| self.has_been_read(it)) || !self.sums(&all, true).0.is_empty()
        all.seals.extend(new);
        all: &mut Vec<Gives>,
        any
        cx: Cx,
        cx: Cx,
        cx: Cx,
        for &id in items
        for &id in items {
        for &id in items {
        for &id in items {
        for it in &found.fields {
        for it in items.iter().map(|&it| &self.hand.items[it]) {
        for l in self.tc.reach.clone().into_iter().rev() {
        from: usize,
        id
        if !bound
        if case.is_none_or(|level| self.tc.m.reach(ty, &mut self.hand.reaches) <= level) {
        if is == Is::Sum {
        if items.is_empty() {
        if its.cut != Cut::No && all.cut == Cut::No {
        if let Is::Stated(says) = is {
        if let Some(&known) = self.hand.projected.get(&(of, label)) {
        if let Some(known) = &self.hand.reach {
        if let Some(known) = self.hand.walks.get(&key) {
        if self.hand.items[id].sum.is_none() {
        if ty == self.kit.numbers {
        if walked.fields.is_empty() && its.seals.is_empty() && its.cut == Cut::No {
        it
        it
        it: Given,
        laid
        laid.items.extend(&listed);
        laid.items.extend(&walked.fields);
        laid.items.extend(self.hand.binders.iter().rev());
        laid.items.extend(self.reach().iter());
        left: &mut [u32; 2],
        left: &mut [u32; 2],
        left[0] = less;
        let (cx, mut all) = (self.cx, Vec::new());
        let (head, had) = (self.tc.m.force(it.ty), left[1]);
        let (k, made) = self.turned_forward(cx, rules, from, it)?;
        let (listed, mut laid) = (self.hand.listed.clone(), Laid::default());
        let (mut all, mut looked, mut left_out) = (Vec::new(), 0, 0);
        let (rules, mut any) = (self.listed_lemmas(), false);
        let (rules, mut more) = (self.listed_lemmas(), Vec::new());
        let (value, ty) = (self.tc.m.value_at(cx, l), self.tc.m.type_at(cx, l));
        let [a, b] = self.sides(head)?;
        let [most, looks] = SUMS.map(|n| if counted { self.tc.more(n) } else { u64::MAX });
        let a_lemma =
        let a_variable = |id: Id| all[id].is == Is::Number && all[id].root == id;
        let all = &self.hand.items;
        let all = laid.missed.get_or_insert_default();
        let all = Vec::from_iter([id].into_iter().chain(own.copied()));
        let binders = Vec::from_iter(self.hand.binders.iter().rev().copied());
        let bound = is == Is::Record && case.is_some_and(names);
        let case = case.or(Some(self.tc.next_rigid()));
        let computed = |tc: &mut crate::Tc| tc.normal_within(TO_COMPUTE, cx, (ty, Val::NONE), true);
        let data = self.tc.m.data(d);
        let found = match counted {
        let given = |&it: &Id| self.hand.items[it].given;
        let head = self.tc.m.force(ty);
        let id = self.hand.items.len();
        let is = self.what_is(cx, given.ty);
        let is = self.what_is(cx, it.ty);
        let it = &self.hand.items[id];
        let it = Rc::new(Walked { fields, missed });
        let it = self.pf(Node::Proj(of, label));
        let it = self.tc.reading(cx, ty).or_else(|| computed(self.tc))?;
        let items = Vec::from_iter(items.iter().filter(|&&it| unasked(&self.hand.items[it])));
        let its = &walked.missed;
        let key = (Vec::from_iter(roots.iter().copied().filter(may)), counted);
        let l = cx.depth - 1;
        let listed =
        let may = |&it: &Id| matches!(self.hand.items[it].is, Is::Record | Is::Other);
        let missed = found.missed;
        let mut all = Vec::new();
        let mut all = Vec::new();
        let mut all = Vec::new();
        let mut fields = Vec::new();
        let mut side = |call: &mut Self, ty| {
        let names = |level| self.tc.m.reach(it.ty, &mut self.hand.reaches) > level;
        let new = Vec::from_iter(its.seals.iter().filter(|d| !all.seals.contains(d)).copied());
        let own = walked
        let plain = data.params.len() == 2 && data.sorts.len() == 1 && data.cons.len() == 2;
        let proof = self.pf(Node::Tm(var, cx.depth));
        let reach = self.reach();
        let serves = |id: &&Id| !a_variable(**id) || self.hand.listed.contains(id);
        let serves = |it: &Item| it.is == Is::Number || as_lemmas && a_lemma(it);
        let sides = side(self, a.1).and_then(|a| Some([a, side(self, b.1)?]));
        let Some(less) = left[0].checked_sub(1) else {
        let takes = |k: u32| {
        let unasked = |it: &Item| !it.asked && !matches!(it.is, Is::Number | Is::Stated(_));
        let unread = |&&it: &&Id| !self.has_been_read(it) && !serves(&self.hand.items[it]);
        let values = Vec::from_iter(key.0.iter().map(given).map(|it| (it.value, it.ty)));
        let var = self.tc.var(cx, l);
        let View::Data(d, _, _, args) = self.tc.m.view(head) else {
        let walked = self.walked(cx, roots, counted);
        let walked = self.walked(self.cx, &self.hand.listed.clone(), true);
        match (sides, left[1].checked_sub(1)) {
        match self.tc.m.view(head) {
        matches!(it.is, Is::Stated(_)) || it.turned.is_some() || matches!(it.sum, Some(Some(_)))
        more
        return Some(first);
        rules: &[Rc<Lemma>],
        rules: &[Rc<Lemma>],
        rules: &[Rc<Lemma>],
        self.collect(cx, rules, (it, None), &mut all, &mut [PARTS, CASES - 1]);
        self.hand.items.push(Item {
        self.hand.items[id].lemma = Some(None);
        self.hand.items[id].sum.clone()?
        self.hand.projected.insert((of, label), it);
        self.hand.reach.insert(all.into()).clone()
        self.hand.walks.insert(key, it.clone());
        self.item(cx, Given { proof, value, ty }, From::AtHand, None)
        self.lay(cx, &binders, counted, laid);
        self.lay(self.cx, &listed, counted, &mut laid);
        self.lay(self.cx, &reach, counted, laid);
        self.tc.m.deeper();
        self.tc.m.open_blanks() != [0; 2]
        self.tc.needs_the_hypotheses();
        self.turn(&all);
        Some((k, self.gives(cx, &[], made).unwrap_or_default()))
        Some(self.tc.m.eval_in(cx.env, it))
        Vec::from_iter(items.iter().filter(serves).map(|&it| all[it].given))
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
        }
        }
        } else if is == Is::Number {
        } else if is == Is::Record {
        } else if let Some(it) = self.statement(cx, ty) {
        });
        };
        };
        };
        };
        };
    ) -> Option<(usize, Vec<Gives>)> {
    ) -> Option<Rc<Sum>> {
    ) {
    /// `case`: the variables from this level on stand for the binders of cases.
    /// `left`: the parts to look at, and the splits to take.
    /// A statement; what the first forward rule makes of it; a record by its fields; a sum. `None`: nothing of it is read.
    /// A variable that is a number is no proof of a premise, unless the list names it.
    /// As a statement or a sum, or by what a rule makes of it.
    /// by the roots, and whether the walk had counts
    /// How many of the variables in reach are no numbers and are not read; `as_lemmas`: nor as lemmas.
    /// Nothing is built on what holds an unknown. A hole of the text is a term like another.
    /// Of a data type that is declared as `⊎` is: each constructor, with the type of its field.
    /// of a field: the item that the walk began at
    /// the depth of the context in which it was met
    /// The facts of the items.
    /// The fields of the binders and of what is in reach are added: each has a walk of its own.
    /// The fields of those that may be records.
    /// The first forward rule is tried on each that has not been asked. Whether one fitted.
    /// The functions among the items that serve as lemmas or turn a goal.
    /// the goal's binders around the part in hand, the outermost first
    /// The last bound first.
    /// The list names it, so it is read as the list's functions are.
    /// The list's terms, with their fields; the goal's binders, the innermost first; what is in reach.
    /// The rules have changed: what was read with them is read again.
    /// The sums among the items, and how many a count has left out.
    /// The type in a form that names no binder of a case, as it is written or computed.
    /// The variable that `cx` has bound last.
    /// What the other rules make of those that one rule has turned.
    /// what the walks over fields did not look into, if they met a field or a seal
    /// Whether a listed term brings something.
    /// whether the forward rules were tried; the first that fitted, and what it made
    all.into_iter().find(|&it| !a_hole(tc, it))
    asked: bool,
    cx: Cx,
    fields: Vec<Id>,
    fn collect(
    fn free_of(&mut self, cx: Cx, ty: Val, case: Option<u32>) -> Option<Val> {
    fn lay(&mut self, cx: Cx, roots: &[Id], counted: bool, laid: &mut Laid) {
    fn projected(&mut self, of: Pf, label: Name) -> Pf {
    fn reach(&mut self) -> Rc<[Id]> {
    fn sum(
    fn turned_from(
    fn what_is(&mut self, cx: Cx, ty: Val) -> Is {
    from: From,
    Function,
    if !a_hole(tc, first) {
    lemma: Option<Option<Rc<Lemma>>>,
    let a_hole = |tc: &crate::Tc, it| matches!(stands(tc, it), Some(For::Hole | For::OwnHole));
    let first = tc.first_open(cx, v)?;
    let mut all = Vec::new();
    Number,
    Other,
    projected: Map<(Pf, Name), Pf>,
    pub binders: Vec<Id>,
    pub fn add_fields(&mut self, cx: Cx, counted: bool, laid: &mut Laid) {
    pub fn asks_the_rules_again(&mut self) {
    pub fn facts(&self, items: &[Id]) -> Vec<Hyp> {
    pub fn functions(&mut self, items: &[Id]) -> Vec<Rc<Lemma>> {
    pub fn givens(&self, items: &[Id]) -> Vec<Given> {
    pub fn gives(&mut self, cx: Cx, rules: &[Rc<Lemma>], it: Given) -> Option<Vec<Gives>> {
    pub fn has_been_read(&self, id: Id) -> bool {
    pub fn innermost(&mut self, cx: Cx) -> Id {
    pub fn is_no_function_at_hand(&mut self, id: Id) {
    pub fn is_open(&mut self, cx: Cx, both: [Val; 2]) -> bool {
    pub fn item(&mut self, cx: Cx, given: Given, from: From, root: Option<Id>) -> Id {
    pub fn laid_out(&mut self, counted: bool) -> Laid {
    pub fn serves(&mut self, id: Id) -> bool {
    pub fn sides(&mut self, head: Val) -> Option<[(ConId, Val); 2]> {
    pub fn sum_of(&mut self, id: Id) -> Option<Rc<Sum>> {
    pub fn sums(&mut self, items: &[Id], counted: bool) -> (Vec<Hyp>, usize) {
    pub fn turn(&mut self, items: &[Id]) -> bool {
    pub fn turned_further(&mut self, items: &[Id]) -> Vec<Hyp> {
    pub fn unread_in_reach(&self, as_lemmas: bool) -> usize {
    pub fn walked(&mut self, cx: Cx, roots: &[Id], counted: bool) -> Rc<Walked> {
    pub given: Given,
    pub is: Is,
    pub items: Vec<Id>,
    pub items: Vec<Item>,
    pub listed: Vec<Id>,
    pub missed: Missed,
    pub missed: Option<Missed>,
    reach: Option<Rc<[Id]>>,
    reaches: antt_values::Reach,
    Record,
    root: Id,
    Some(tc.open.get(it.ok()?.0 as usize)?.stands)
    Stated(Stated),
    Sum,
    sum: Option<Option<Rc<Sum>>>,
    tc.m.every_open(v, &mut Default::default(), &mut all);
    turned: Option<(usize, Rc<[Gives]>)>,
    walks: Map<(Vec<Id>, bool), Rc<Walked>>,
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
#[derive(Clone, Copy, PartialEq)]
#[derive(Clone, Default)]
#[derive(Default)]
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What is at hand: the list's terms, the goal's binders, the variables in reach, and the fields of those that are records.
/// A term at hand, by its place in [`Hand::items`].
/// How many parts of one term's type are looked at: a type may compute to pairs without end.
/// The cases of one sum.
/// The fields of some items.
/// The first blank or level that is open in the value and is no hole.
/// The steps in which a type may compute the binder of a case away.
/// The sums that are taken apart within the counts, and those that are looked at for that.
/// What a blank from outside the call stands for.
/// What is at hand for one statement, in the order of reading.
const CASES: u32 = 16;
const PARTS: u32 = 1_024;
const SUMS: [u64; 2] = [16, 64];
const TO_COMPUTE: u64 = 500;
impl Call<'_, '_, '_> {
pub enum Is {
pub fn stands(tc: &crate::Tc, it: antt_values::Opening) -> Option<For> {
pub fn unknown(tc: &mut crate::Tc, cx: Cx, v: Val) -> Option<antt_values::Opening> {
pub struct Hand {
pub struct Item {
pub struct Laid {
pub struct Walked {
pub type Id = usize;
use antt_tree::call::For;
use antt_values::globals::Field;
use antt_values::{ConId, Cx, Entry, Map, Name, Val, View};
use crate::fields::{self, Cut, Missed};
use crate::list::Function;
use std::rc::Rc;
use super::Call;
use super::proof::{Node, Pf};
use super::read::Stated;
use super::rules::{Given, Lemma};
use super::solve::{From, Gives, Hyp, Sum};
}
}
}
}
}
}
}
}
