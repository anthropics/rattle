// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What is at hand: the list's terms, the goal's binders, the variables in reach, and the fields of those that are records.

use super::Call;
use super::proof::{Node, Pf};
use super::read::Stated;
use super::rules::{Given, Lemma};
use super::solve::{From, Gives, Hyp, Sum};
use crate::fields::{self, Cut, Missed};
use crate::list::Function;
use antt_tree::call::For;
use antt_values::globals::Field;
use antt_values::{ConId, Cx, Entry, Map, Name, Val, View};
use std::rc::Rc;

/// The sums that are taken apart within the counts, and those that are looked at for that.
const SUMS: [u64; 2] = [16, 64];
/// The cases of one sum.
const CASES: u32 = 16;
/// How many parts of one term's type are looked at: a type may compute to pairs without end.
const PARTS: u32 = 1_024;

/// The steps in which a type may compute the binder of a case away.
const TO_COMPUTE: u64 = 500;

#[derive(Clone, Copy, PartialEq)]
pub enum Is {
    Number,
    Stated(Stated),
    Record,
    Function,
    Sum,
    Other,
}

/// A term at hand, by its place in [`Hand::items`].
pub type Id = usize;

pub struct Item {
    pub given: Given,
    pub is: Is,
    from: From,
    /// of a field: the item that the walk began at
    root: Id,
    /// the depth of the context in which it was met
    cx: Cx,
    /// whether the forward rules were tried; the first that fitted, and what it made
    asked: bool,
    turned: Option<(usize, Rc<[Gives]>)>,
    sum: Option<Option<Rc<Sum>>>,
    lemma: Option<Option<Rc<Lemma>>>,
}

/// The fields of some items.
#[derive(Default)]
pub struct Walked {
    fields: Vec<Id>,
    pub missed: Missed,
}

#[derive(Default)]
pub struct Hand {
    pub items: Vec<Item>,
    pub listed: Vec<Id>,
    /// the goal's binders around the part in hand, the outermost first
    pub binders: Vec<Id>,
    reach: Option<Rc<[Id]>>,
    /// by the roots, and whether the walk had counts
    walks: Map<(Vec<Id>, bool), Rc<Walked>>,
    projected: Map<(Pf, Name), Pf>,
    reaches: antt_values::Reach,
}

/// What is at hand for one statement, in the order of reading.
#[derive(Clone, Default)]
pub struct Laid {
    pub items: Vec<Id>,
    /// what the walks over fields did not look into, if they met a field or a seal
    pub missed: Option<Missed>,
}

impl Call<'_, '_, '_> {
    pub fn item(&mut self, cx: Cx, given: Given, from: From, root: Option<Id>) -> Id {
        let is = self.what_is(cx, given.ty);
        let id = self.hand.items.len();
        self.hand.items.push(Item {
            given,
            is,
            from,
            root: root.unwrap_or(id),
            cx,
            asked: false,
            turned: None,
            sum: None,
            lemma: None,
        });
        id
    }

    fn what_is(&mut self, cx: Cx, ty: Val) -> Is {
        if ty == self.kit.numbers {
            return Is::Number;
        } else if let Some(it) = self.statement(cx, ty) {
            return Is::Stated(it);
        }
        let head = self.tc.m.force(ty);
        match self.tc.m.view(head) {
            View::Data(d, ..) if d == self.kit.nat.0 => Is::Number,
            View::Data(..) if self.sides(head).is_some() => Is::Sum,
            View::RecTy(..) | View::Record(..) => Is::Record,
            View::Pi(..) if self.tc.term_pi(head).is_some() => Is::Function,
            _ => Is::Other,
        }
    }

    /// The variable that `cx` has bound last.
    pub fn innermost(&mut self, cx: Cx) -> Id {
        let l = cx.depth - 1;
        let (value, ty) = (self.tc.m.value_at(cx, l), self.tc.m.type_at(cx, l));
        let var = self.tc.var(cx, l);
        let proof = self.pf(Node::Tm(var, cx.depth));
        self.item(cx, Given { proof, value, ty }, From::AtHand, None)
    }

    /// Nothing is built on what holds an unknown. A hole of the text is a term like another.
    pub fn is_open(&mut self, cx: Cx, both: [Val; 2]) -> bool {
        self.tc.m.open_blanks() != [0; 2]
            && both.iter().any(|&it| unknown(self.tc, cx, it).is_some())
    }

    /// The last bound first.
    fn reach(&mut self) -> Rc<[Id]> {
        if let Some(known) = &self.hand.reach {
            return known.clone();
        }
        self.tc.needs_the_hypotheses();
        let (cx, mut all) = (self.cx, Vec::new());
        for l in self.tc.reach.clone().into_iter().rev() {
            let m = &mut *self.tc.m;
            let (ty, value) = (m.type_at(cx, l), m.value_at(cx, l));
            let a_term = matches!(m.entry_at(cx, l), Entry::Var | Entry::Let);
            // (of a statement only the type counts)
            if a_term
                && ty != Val::NONE
                && !self.is_open(cx, [ty; 2])
                && (!self.is_open(cx, [value; 2]) || self.statement(cx, ty).is_some())
            {
                let var = self.tc.var(cx, l);
                let proof = self.pf(Node::Tm(var, cx.depth));
                all.push(self.item(cx, Given { proof, value, ty }, From::AtHand, None));
            }
        }
        self.hand.reach.insert(all.into()).clone()
    }

    /// Of a data type that is declared as `⊎` is: each constructor, with the type of its field.
    pub fn sides(&mut self, head: Val) -> Option<[(ConId, Val); 2]> {
        let View::Data(d, _, _, args) = self.tc.m.view(head) else {
            return None;
        };
        (args.len() == 2).then_some(())?;
        let data = self.tc.m.data(d);
        let takes = |k: u32| {
            let con = &data.cons[k as usize];
            matches!(*con.fields, [Field::Ext(t)] if self.tc.m.terms.var(t) == Some(1 - k))
                && con.dims == 0
        };
        let plain = data.params.len() == 2 && data.sorts.len() == 1 && data.cons.len() == 2;
        (plain && takes(0) && takes(1))
            .then(|| [0, 1].map(|k| (ConId(data.first_con.0 + k), args.get(k as usize))))
    }

    fn projected(&mut self, of: Pf, label: Name) -> Pf {
        if let Some(&known) = self.hand.projected.get(&(of, label)) {
            return known;
        }
        let it = self.pf(Node::Proj(of, label));
        self.hand.projected.insert((of, label), it);
        it
    }

    /// The fields of those that may be records.
    pub fn walked(&mut self, cx: Cx, roots: &[Id], counted: bool) -> Rc<Walked> {
        let may = |&it: &Id| matches!(self.hand.items[it].is, Is::Record | Is::Other);
        let key = (Vec::from_iter(roots.iter().copied().filter(may)), counted);
        if let Some(known) = self.hand.walks.get(&key) {
            return known.clone();
        }
        let given = |&it: &Id| self.hand.items[it].given;
        let values = Vec::from_iter(key.0.iter().map(given).map(|it| (it.value, it.ty)));
        let found = match counted {
            true => fields::of(self.tc, cx.depth, &values),
            false => fields::all_of(self.tc, cx.depth, &values),
        };
        let mut fields = Vec::new();
        for it in &found.fields {
            // (a listed record is read by its fields at once, as if they were listed; its term may hold a hole)
            let root = key.0[it.root];
            let listed = self.hand.listed.contains(&root);
            let written = listed && !self.for_search;
            if self.is_open(cx, [it.ty, if written { it.ty } else { it.value }]) {
                continue;
            }
            let from = self.hand.items[root].given.proof;
            let proof = (found.path(it).into_iter()).fold(from, |of, f| self.projected(of, f));
            let (value, ty) = (it.value, it.ty);
            let from = if listed { From::AtHand } else { From::Field };
            fields.push(self.item(cx, Given { proof, value, ty }, from, Some(root)));
        }
        let missed = found.missed;
        let it = Rc::new(Walked { fields, missed });
        self.hand.walks.insert(key, it.clone());
        it
    }

    fn lay(&mut self, cx: Cx, roots: &[Id], counted: bool, laid: &mut Laid) {
        let walked = self.walked(cx, roots, counted);
        laid.items.extend(&walked.fields);
        let its = &walked.missed;
        if walked.fields.is_empty() && its.seals.is_empty() && its.cut == Cut::No {
            return;
        }
        let listed =
            |v: &Val| (self.hand.listed.iter()).any(|&it| self.hand.items[it].given.value == *v);
        let all = laid.missed.get_or_insert_default();
        if its.cut != Cut::No && all.cut == Cut::No {
            (all.cut, all.not_entered) = (its.cut, its.not_entered);
        }
        (all.large).extend(its.large.iter().filter(|v| !listed(v)));
        let new = Vec::from_iter(its.seals.iter().filter(|d| !all.seals.contains(d)).copied());
        all.seals.extend(new);
    }

    /// The list's terms, with their fields; the goal's binders, the innermost first; what is in reach.
    pub fn laid_out(&mut self, counted: bool) -> Laid {
        let (listed, mut laid) = (self.hand.listed.clone(), Laid::default());
        laid.items.extend(&listed);
        self.lay(self.cx, &listed, counted, &mut laid);
        laid.items.extend(self.hand.binders.iter().rev());
        laid.items.extend(self.reach().iter());
        laid
    }

    /// The fields of the binders and of what is in reach are added: each has a walk of its own.
    pub fn add_fields(&mut self, cx: Cx, counted: bool, laid: &mut Laid) {
        let binders = Vec::from_iter(self.hand.binders.iter().rev().copied());
        self.lay(cx, &binders, counted, laid);
        let reach = self.reach();
        self.lay(self.cx, &reach, counted, laid);
    }

    /// The first forward rule is tried on each that has not been asked. Whether one fitted.
    pub fn turn(&mut self, items: &[Id]) -> bool {
        let unasked = |it: &Item| !it.asked && !matches!(it.is, Is::Number | Is::Stated(_));
        let items = Vec::from_iter(items.iter().filter(|&&it| unasked(&self.hand.items[it])));
        if items.is_empty() {
            return false;
        }
        let (rules, mut any) = (self.listed_lemmas(), false);
        for &id in items
            .into_iter()
            .filter(|_| rules.iter().any(|it| it.forward))
        {
            let (cx, given) = (self.hand.items[id].cx, self.hand.items[id].given);
            let turned = self.turned_from(cx, &rules, 0, given);
            any |= turned.is_some();
            let it = &mut self.hand.items[id];
            (it.asked, it.turned) = (true, turned.map(|(k, gives)| (k, gives.into())));
        }
        any
    }

    fn turned_from(
        &mut self,
        cx: Cx,
