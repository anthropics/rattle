// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Lemmas at atoms: instances by triggers (Detlefs, Nelson and Saxe), with their premises.
//!
//! A round goes through the atoms, the goal's first, and through those that instances bring. An instance whose premises are plain to see is taken at once.
//! The others wait until no atom is left, and are then tried from the last found on: its facts are the likeliest to serve those found earlier.

use super::Call;
use super::means::Ended;
use super::proof::{Node, Pf};
use super::read::{Atom, Stated};
use super::rules::{Applied, Given, Lemma, PARTS, Pattern, Unfit, statements};
use super::solve::{From, Gives, How, Hyp};
use super::write::Ex;
use crate::matcher::HeldBack;
use antt_values::{Cx, Map, Name, Set, Tag, Val, View};
use std::collections::VecDeque;
use std::rc::Rc;

/// The bounds of one round: instances, steps to a larger atom, statements of premises.
pub const TAKEN: usize = 64;
pub const GROWN: usize = 8;
pub const TRIED: usize = 32;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Round {
    /// the lemmas at the atoms that fit them
    Plain,
    /// the implications that have no variable, at each atom that their result names
    Implications,
    /// the instances that the bound on premises left out, or that name their atom only under an operation
    LeftOut,
}

/// The late readings, each with whether a match has asked for it.
#[derive(Default)]
pub struct Late {
    /// implications at each atom, and a second fit by η
    pub each_atom: HeldBack,
    /// at the calls that a fired clause has left
    pub fired: HeldBack,
    /// at the other writings of an atom
    pub writings: HeldBack,
}

pub struct Ask<'x> {
    pub round: Round,
    /// all that serve in this round, in order, rules too
    pub lemmas: &'x [Rc<Lemma>],
    /// what is at hand, without instances
    pub hyps: &'x [Hyp],
    /// the terms at hand, which may be premises
    pub givens: &'x [Given],
    /// those that the last attempt has read, the goal's first
    pub atoms: &'x [Atom],
    /// for the attempts at premises
    pub how: How,
    /// the count of steps at which it gives up
    pub until: u64,
}

/// What the rounds at one statement have brought.
#[derive(Default)]
pub struct Taken {
    pub hyps: Vec<Hyp>,
    /// the premises that were not proved, as types
    pub wanted: Vec<Val>,
    /// a lemma fitted an atom
    pub fitted: bool,
    /// a bound was met, or the steps were spent
    pub cut: bool,
    /// [`Round::LeftOut`] has something to try
    pub left_out: bool,
    /// the lemmas, by [`Lemma::number`], of which nothing showed the levels
    pub no_levels: Vec<u32>,
    /// nothing was found for an argument in `⦃ ⦄`
    pub no_instance: bool,
    /// each lemma with what its instances say
    met: Set<(u32, Vec<Said>)>,
    used: Set<u32>,
    waiting: Vec<Waiting>,
    from: Map<Atom, Origin>,
    /// the atoms that instances have let in
    brought: Vec<Atom>,
    /// The statements that were not proved, each with what may change that.
    failed: Map<Val, Failed>,
    /// of each fact in `hyps`, its atoms
    atoms: Vec<Vec<Atom>>,
}

/// How an atom came.
#[derive(Clone, Copy, Default)]
struct Origin {
    grown: usize,
    /// the lemma that brought it, if that had fitted by η
    by_eta: Option<u32>,
    /// the lemma in whose result it stands, while the premises are not proved: that lemma is not taken there
    held_by: Option<u32>,
}

struct Waiting {
    it: Rc<Instance>,
    from: Origin,
    size: u32,
    /// the premise that was not proved
    wants: Option<Val>,
}

struct Failed {
    /// how many hypotheses and facts there were
    had: [usize; 2],
    /// the atoms that have to do with it; `None`: not known
    group: Option<Set<Atom>>,
}

struct Instance {
    lemma: u32,
    applied: Applied,
    /// the atoms of its result and of its premises, each with whether it stands under an operation
    says: Vec<(Atom, bool)>,
    asks: Vec<Atom>,
    /// it says only that an atom equals itself
    idle: bool,
    /// the statements in its result; whether all of them hold, since it has no sum in it
    said: (Vec<Said>, bool),
}

#[derive(Default)]
pub struct Known {
    pub late: Late,
    pub no_levels: Vec<u32>,
    pub no_instance: bool,
    /// a match was left out or broken off, since the steps for it are spent
    pub(super) unpaid: bool,
    pub(super) rules: super::rules::Known,
    /// by lemma, trigger, place, context and whether calls that have fired are read
    fits: Map<(u32, Val, Val, Val, bool), Option<Rc<Instance>>>,
    /// the statements of premises, by context
    proved: Map<(Val, Val), Pf>,
    all_triggers: Map<u32, Rc<[Pattern]>>,
    sizes: Map<Val, u32>,
}

impl Known {
    pub(super) fn missed(&mut self, of: &Lemma, why: Option<&Unfit>) {
        match why {
            Some(Unfit::Levels) if !self.no_levels.contains(&of.number) => {
                self.no_levels.push(of.number)
            }
            Some(Unfit::Instance) => self.no_instance = true,
            _ => {}
        }
    }
}

/// What is left to a round.
struct Left {
    instances: usize,
    statements: usize,
    atoms: VecDeque<Atom>,
    seen: Set<Atom>,
    /// the hypotheses and then the facts taken
    facts: Vec<Hyp>,
    said: Set<Said>,
    /// the atoms of what rules have turned the premises in hand into
    turned: Vec<Atom>,
    /// premises that are no statements, and that nothing gives
    lacking: Vec<Val>,
    /// no attempt is made at a premise
    at_sight: bool,
}

/// A statement over the atoms.
type Said = (std::mem::Discriminant<Stated>, [Ex; 2]);

impl Call<'_, '_, '_> {
    /// One round, which adds to `taken`. Whether it has brought a fact.
    pub fn instances(&mut self, cx: Cx, ask: &Ask, taken: &mut Taken) -> bool {
        self.enters(cx);
        let (had, was_cut) = (taken.hyps.len(), self.tc.matcher.cut_short.get());
        let mut left = Left {
            instances: TAKEN,
            statements: TRIED,
            atoms: VecDeque::new(),
            seen: Set::default(),
            facts: [ask.hyps, &taken.hyps].concat(),
            said: Set::default(),
            turned: Vec::new(),
            lacking: Vec::new(),
            at_sight: false,
        };
        for it in &left.facts {
            if let Gives::Fact(it, _) = it.gives {
                left.said.extend(self.said(cx, it));
            }
        }
        let new = |it: &&Atom| !self.writings(**it).is_empty() && left.seen.insert(**it);
        left.atoms = (ask.atoms.iter().chain(&taken.brought).filter(new).copied()).collect();
        let serves = |it: &&Rc<Lemma>| {
            let implication = || it.has_no_variable() && (it.has_a_premise() || it.has_levels());
            it.at_atoms && (ask.round != Round::Implications || implication())
        };
        // (a hypothesis may be listed too)
        let mut terms = Set::default();
        let once = |it: &&Rc<Lemma>| terms.insert(it.term());
        let lemmas = ask.lemmas.iter().filter(serves).filter(once);
        let lemmas = Vec::from_iter(lemmas.map(|it| {
            let all = ask.round == Round::Implications || self.lemmas.late.each_atom.on;
            (&**it, self.triggers_for(cx, it, all))
        }));
        for (lemma, _) in lemmas.iter().filter(|it| it.0.triggers.is_empty()) {
            if let Some(it) = self.instance(cx, ask, lemma, (Val::NONE, Val::NONE)) {
                self.meet(cx, ask, (taken, &mut left), it, None);
            }
        }
        loop {
            while let Some(atom) = left.atoms.pop_front() {
                self.at_an_atom(cx, ask, &lemmas, (taken, &mut left), atom);
            }
            if !self.try_the_premises(cx, ask, taken, &mut left) {
                break;
            }
        }
        let mut seen = Set::default();
        let wanted = (taken.waiting.iter().filter_map(|it| it.wants)).chain(left.lacking);
        taken.wanted = wanted.filter(|&it| seen.insert(it)).collect();
        taken.cut |= self.tc.matcher.cut_short.get() != was_cut
            || std::mem::take(&mut self.lemmas.unpaid)
            || self.tc.steps() > ask.until;
        if ask.round == Round::Plain && !self.lemmas.late.each_atom.wanted.get() {
            self.look_for_later_triggers(cx, &lemmas, &left.seen);
        }
        let idle = |it: &&Rc<Lemma>| it.has_levels() && it.has_no_variable();
        let idle = ask.lemmas.iter().filter(idle).map(|it| it.number);
        taken.no_levels = (self.lemmas.no_levels.iter().copied().chain(idle))
            .filter(|it| !taken.used.contains(it))
            .collect();
        taken.no_instance = self.lemmas.no_instance;
        taken.hyps.len() > had
    }

    fn triggers_for(&mut self, cx: Cx, of: &Lemma, all: bool) -> Rc<[Pattern]> {
        if !(all && of.has_no_variable()) {
            return of.triggers[..].into();
        }
        if !self.lemmas.all_triggers.contains_key(&of.number) {
            let all = self.triggers(cx, of, true);
            self.lemmas.all_triggers.insert(of.number, all.into());
        }
        self.lemmas.all_triggers[&of.number].clone()
    }

    /// Asks for implications at each atom, if one has a trigger that has not served and may fit.
    fn look_for_later_triggers(
        &mut self,
        cx: Cx,
        lemmas: &[(&Lemma, Rc<[Pattern]>)],
        atoms: &Set<Atom>,
    ) {
        for (lemma, first) in lemmas {
            let all = self.triggers_for(cx, lemma, true);
            for later in all.iter().filter(|_| all.len() > first.len()) {
                let fits = |&atom: &Atom| self.may_trigger(cx, later, atom, 0);
                if first.iter().all(|it| it.value != later.value) && atoms.sorted().iter().any(fits)
                {
                    self.lemmas.late.each_atom.asked();
                    return;
                }
            }
        }
    }

    /// A trigger that names no variable and no level of its lemma fits its own atom alone.
    fn may_trigger(&mut self, cx: Cx, trigger: &Pattern, atom: Atom, writing: usize) -> bool {
        match trigger.closed {
            true => writing == 0 && self.atom(cx, trigger.value) == atom,
            false => (self.writings(atom).get(writing).copied())
                .is_some_and(|it| self.may_fit(trigger, it)),
        }
    }

    fn at_an_atom(
        &mut self,
        cx: Cx,
        ask: &Ask,
        lemmas: &[(&Lemma, Rc<[Pattern]>)],
        (taken, left): (&mut Taken, &mut Left),
        atom: Atom,
    ) {
        let (mut writing, mut idle) = (0, false);
        while writing < self.writings(atom).len() && (writing == 0 || idle) {
            let place = self.writings(atom)[writing];
            for (lemma, triggers) in lemmas {
                for trigger in triggers.iter() {
                    if self.tc.steps() > ask.until {
                        taken.cut = true;
                        return left.atoms.clear();
                    }
                    self.tc.m.tick();
                    if !self.may_trigger(cx, trigger, atom, writing) {
                        continue;
                    }
                    let pattern = if trigger.closed {
                        Val::NONE
                    } else {
                        trigger.value
                    };
                    let Some(it) = self.instance(cx, ask, lemma, (pattern, place)) else {
                        continue;
                    };
                    match it.idle {
                        true => idle |= self.lemmas.late.writings.asked(),
                        false => self.meet(cx, ask, (taken, left), it, Some((atom, place))),
                    }
                }
            }
            writing += 1;
        }
    }

    /// The lemma where the pattern fits the place.
    fn instance(
        &mut self,
        cx: Cx,
        ask: &Ask,
        lemma: &Lemma,
        (pattern, place): (Val, Val),
    ) -> Option<Rc<Instance>> {
        let place = if pattern == Val::NONE { pattern } else { place };
        let fired = self.lemmas.late.fired.on;
        let key = (lemma.number, pattern, place, cx.env.list, fired);
        if let Some(known) = self.lemmas.fits.get(&key) {
            return known.clone();
        }
        let find = |call: &mut Self| {
            let all = (lemma, lemma.arguments());
            let applied = call.applied(cx, all, (pattern, place), Some(ask.givens));
            call.lemmas.missed(lemma, applied.as_ref().err());
            // (more terms may come to hand)
            let lasts = !matches!(applied, Err(Unfit::Instance));
            let it = (applied.ok()).and_then(|it| call.looked_at(cx, ask, lemma, it));
            (it, lasts)
        };
        // (one match may take all that is left of a share)
        let (it, lasts) = match ask.until {
            u64::MAX => find(self),
            until => {
                let steps = until.saturating_sub(self.tc.steps()) + 1;
                let found = crate::tc::within(self, |it| it.tc, steps, find);
                self.lemmas.unpaid |= found.is_none();
                found.unwrap_or_default()
            }
        };
        if lasts {
