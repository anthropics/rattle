// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The list's functions: rules, which turn a statement of another form, and lemmas at an atom.

use super::Call;
use super::proof::{Node, Pf};
use super::read::Stated;
use super::solve::Gives;
use crate::list::Function;
use crate::matcher::{Binds, Costly, Key, LooksUp, Var, Vars};
use crate::tc::RIGID;
use antt_values::{Cx, DataId, Level, Machine, Map, Ren, Tag, Tm, Val, View};
use std::cell::Cell;
use std::rc::Rc;

/// How many parts of a type are looked at: it may compute to arguments or pairs without end.
pub const PARTS: usize = 1_024;

/// A function that is read, with what it serves as.
pub struct Lemma {
    /// in the order in which the call has read them
    pub number: u32,
    pub function: Function,
    pub forward: bool,
    pub backward: bool,
    pub at_atoms: bool,
    /// under how many variables its term stands
    depth: u32,
    args: Vec<Arg>,
    /// the arguments that the rest of the type names as it is written: a match may note these
    vars: Vec<Var>,
    in_brackets: Vec<Key>,
    /// of a rule, the side that is not read
    unread: Option<Pattern>,
    /// the atoms of each statement in its result
    pub(super) atoms: Vec<Vec<Val>>,
    /// those at which it is taken first
    pub(super) triggers: Vec<Pattern>,
    /// It is `P → Q`, and `Q` is not read unless a rule turns it.
    pub(super) to_be_turned: bool,
}

struct Arg {
    var: Var,
    value: Val,
    pi: Val,
    named: bool,
    in_brackets: bool,
    /// whether nothing depends on it, once that has been asked
    premise: Cell<Option<bool>>,
}

#[derive(Clone, Copy)]
pub struct Pattern {
    pub value: Val,
    /// it stands for `value → ⊥`
    denied: bool,
    /// it names no variable and no level of its lemma
    pub closed: bool,
    head: Option<Head>,
}

/// What the head form of each instance is made by.
type Head = (u8, u32);

/// A term with its value and type.
#[derive(Clone, Copy)]
pub struct Given {
    pub proof: Pf,
    pub value: Val,
    pub ty: Val,
}

/// A lemma at what a match has found.
pub struct Applied {
    head: (Pf, Val),
    /// each argument; of a premise, a variable that stands in for its proof
    args: Vec<(Option<Pf>, Val)>,
    /// their types
    pub premises: Vec<Val>,
    /// those that stand in `⦃ ⦄`, and were looked up in vain
    pub looked_for: Vec<Val>,
    /// what is left of the type
    pub ty: Val,
    pub by_eta: bool,
}

pub enum Unfit {
    No,
    /// a level was not found
    Levels,
    /// nothing was found for an argument in `⦃ ⦄`
    Instance,
}

#[derive(Default)]
pub struct Known {
    lemmas: u32,
    reach: antt_values::Reach,
    heads: Map<Val, Option<Head>>,
    at_levels: Map<(u32, Vec<Level>), Option<(Tm, Val)>>,
    /// by rule, type, context and whether calls that have fired are read
    turned: Map<(u32, Val, Val, bool), Option<Rc<Applied>>>,
}

impl Lemma {
    fn vars(&self) -> Vars<'_> {
        Vars::new(&self.vars, &self.function.levels, true)
    }

    pub fn has_levels(&self) -> bool {
        !self.function.levels.is_empty()
    }

    /// No argument has to be shown.
    pub fn has_no_variable(&self) -> bool {
        (self.args.iter()).all(|it| !it.named || it.in_brackets || it.premise.get() == Some(true))
    }

    pub fn has_a_premise(&self) -> bool {
        let premise = |it: &Arg| !it.in_brackets && (!it.named || it.premise.get() == Some(true));
        self.args.iter().any(premise)
    }

    /// With the depth at which it stands.
    pub fn term(&self) -> (Tm, u32) {
        (self.function.term, self.depth)
    }

    pub fn arguments(&self) -> usize {
        self.args.len()
    }
}

impl Call<'_, '_, '_> {
    /// The function is a term of `cx`; `at_hand`: the list does not name it. `None`: it is neither.
    pub fn lemma(&mut self, cx: Cx, function: Function, at_hand: bool) -> Option<Rc<Lemma>> {
        let (mut args, mut result) = (Vec::new(), function.ty);
        while self.statement(cx, result).is_none()
            && let Some((dom, pi)) = self.tc.term_pi(result)
        {
            (args.len() < PARTS).then_some(())?;
            let (l, x) = self.tc.rigid(dom);
            let named = self.tc.mentions_its_variable(pi);
            args.push(Arg {
                var: Var {
                    key: Key::Rigid(l),
                    own: 0,
                    ty: dom,
                },
                value: x,
                pi,
                named,
                in_brackets: function.in_brackets.get(args.len()) == Some(&true),
                premise: Cell::new((!named).then_some(true)),
            });
            result = self.tc.m.pi_cod(pi, x);
        }
        let of = |keeps: fn(&Arg) -> bool| args.iter().filter(move |it| keeps(it)).map(|it| it.var);
        self.lemmas.rules.lemmas += 1;
        let mut it = Lemma {
            number: self.lemmas.rules.lemmas - 1,
            depth: cx.depth,
            vars: of(|it| it.named).collect(),
            in_brackets: of(|it| it.in_brackets).map(|it| it.key).collect(),
            function,
            forward: false,
            backward: false,
            at_atoms: false,
            unread: None,
            atoms: Vec::new(),
            triggers: Vec::new(),
            to_be_turned: false,
            args,
        };
        let (own, value) = self.tc.rigid(result);
        let stated = match self.is_read(cx, result, true, &mut { PARTS }) {
            true => self.statements_in(cx, (value, result)),
            false => Vec::new(),
        };
        if let Some((proof, last)) = it.args.last().map(|it| (it.value, it.var.ty)) {
            let read = self.is_read(cx, last, false, &mut { PARTS })
                && !self.statements_in(cx, (proof, last)).is_empty();
            if !read && !at_hand && self.is_read(cx, result, false, &mut { PARTS }) {
                it.unread = self.unread(cx, &it, last, true);
                it.forward = it.unread.is_some();
            } else if read && self.statement(cx, result).is_none() {
                it.unread = (self.unread(cx, &it, result, false))
                    .filter(|_| !at_hand || self.may_be_proved_by_what_is_at_hand(result));
                it.backward = it.unread.is_some();
            }
            let form = self.tc.m.force(result);
            it.to_be_turned = matches!(&it.args[..], [it] if !it.named)
                && stated.is_empty()
                && (read || at_hand)
                && !matches!(self.tc.m.view(form), View::RecTy(..));
        }
        if !it.forward || !it.in_brackets.is_empty() {
            // (the premises come last)
            let plain = it.args.iter().filter(|it| !it.in_brackets);
            let mut later = plain.skip_while(|it| it.named);
            let stated = match later.all(|it| self.is_a_premise(cx, it)) {
                true => stated,
                false => Vec::new(),
            };
            for one in &stated {
                let atoms = self.atoms_written(*one);
                let reach = &mut self.lemmas.rules.reach;
                let of_the_arguments = |it: &Val| self.tc.m.reach(*it, reach) <= own;
                let atoms = atoms.into_iter().map(|it| it.0).filter(of_the_arguments);
                it.atoms.push(atoms.collect());
            }
            it.triggers = self.triggers(cx, &it, false);
            let at_once = !stated.is_empty() && it.has_no_variable() && !it.has_levels();
            it.at_atoms = !it.triggers.is_empty() || at_once || it.to_be_turned;
        }
        (it.forward || it.backward || it.at_atoms).then(|| it.into())
    }

    /// The statements among the parts of the type, in records and in the sides of sums.
    pub(super) fn statements_in(&mut self, cx: Cx, it: (Val, Val)) -> Vec<Stated> {
        let (mut all, mut todo, mut left) = (Vec::new(), vec![it], PARTS);
        while let Some((value, ty)) = todo.pop().filter(|_| left > 0) {
            left -= 1;
            if let Some(it) = self.statement(cx, ty) {
                all.push(it);
                continue;
            }
            let ty = self.tc.m.force(ty);
            if let Some(sides) = self.sides(ty) {
                todo.extend(sides.map(|it| (self.tc.rigid(it.1).1, it.1)).iter().rev());
            } else if let Some((.., labels)) = self.tc.m.record_fields(ty) {
                let m = &mut *self.tc.m;
                let labels = m.terms.labels(labels).iter().enumerate().rev();
                todo.extend(labels.map(|(k, &f)| (m.proj(value, f), m.field_type(ty, value, k))));
            }
        }
        all
    }

    /// A statement, or a structural record of such; or of `sums` too.
    pub(super) fn is_read(&mut self, cx: Cx, ty: Val, sums: bool, left: &mut usize) -> bool {
        self.tc.m.deeper();
        if self.statement(cx, ty).is_some() {
            return true;
        }
        let ty = self.tc.m.force(ty);
        let View::RecTy(_, fields) = self.tc.m.view(ty) else {
            return sums && self.sides(ty).is_some();
        };
        let record = self.tc.rigid(ty).1;
        (0..fields.len()).all(|k| {
            *left = left.saturating_sub(1);
            let field = self.tc.m.field_type(ty, record, k);
            *left > 0 && self.is_read(cx, field, sums, left)
        })
    }

    /// No universe, and no data type without an index: a function at hand that ends there is more likely an operation than a proof.
    fn may_be_proved_by_what_is_at_hand(&mut self, ty: Val) -> bool {
        let ty = self.tc.m.force(ty);
        match self.tc.m.view(ty) {
            View::Type(_) => false,
            View::Data(d, _, _, args) => args.len() > self.tc.m.data(d).params.len(),
            _ => true,
        }
    }

    /// The side as a rule's pattern: nothing depends on the last argument, and the side shows the others.
    fn unread(&mut self, cx: Cx, of: &Lemma, side: Val, premise: bool) -> Option<Pattern> {
        let denied = premise.then(|| self.denied(side)).flatten();
        let value = denied.unwrap_or(side);
        let form = self.tc.m.force(value);
        if matches!(self.tc.m.view(form), View::Pi(..) | View::RecTy(..)) {
            return None;
        }
        let (last, others) = of.args.split_last()?;
        let shown = self.shown_by(cx, of, value);
        let is_shown = |it: &Arg| it.in_brackets || shown.contains(&it.var.key);
        (others.iter().all(is_shown) && self.is_a_premise(cx, last)).then(|| Pattern {
            value,
            denied: denied.is_some(),
            closed: false,
            head: self.head(value),
        })
    }

    /// `A`, of `A → ⊥`.
    fn denied(&mut self, ty: Val) -> Option<Val> {
        let (dom, pi) = self.tc.term_pi(ty)?;
        let x = self.tc.rigid(dom).1;
        let cod = self.tc.m.pi_cod(pi, x);
        self.is_data(cod, self.kit.bottom.0).then_some(dom)
    }

    fn is_data(&mut self, ty: Val, d: DataId) -> bool {
        let ty = self.tc.m.force(ty);
        matches!(self.tc.m.view(ty), View::Data(its, ..) if its == d)
    }

    fn is_a_premise(&mut self, cx: Cx, it: &Arg) -> bool {
        let known = it.premise.get().unwrap_or_else(|| {
            !self.is_data(it.var.ty, self.kit.nat.0) && self.tc.nothing_depends_on_it(cx, it.pi)
        });
        it.premise.set(Some(known));
        known
    }

    /// The variables that a match of the part with itself notes.
    fn shown_by(&mut self, cx: Cx, of: &Lemma, part: Val) -> Vec<Key> {
        if of.vars.is_empty() || !self.tc.names_a_rigid(part) {
            return Vec::new();
        }
        let (vars, pattern) = (of.vars(), (part, Val::NONE));
        let Some(noted) = self.tc.candidate(cx, vars, pattern, (part, None)) else {
            return Vec::new();
        };
        let mut shown = Vec::from_iter(noted.terms.iter().map(|it| it.0));
        if shown.len() < of.vars.len() {
            // (What is noted under a binder has to have a term, and a form of the cube fits itself unread. So the place is written
            // at variables of a context.)
            let (mut under, mut put) = (cx, Vec::new());
            for arg in &of.args {
