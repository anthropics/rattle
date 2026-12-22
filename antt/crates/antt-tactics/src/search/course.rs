


































                    ..
                    had_a_proof: false,
                    levels: 1..,
                    None => return Err(call.refusal_with_advice(goal, &tried)),
                    return Ok(());
                    Some(found) => found,
                    tried.notes(ended, unknowns);
                _ => {}
                call.tc.has_refused(&no);
                false => self.rules.search.met.later_premises,
                Head::Body(body) => self.tc.m.instantiate(body, &args),
                Head::Function(term, _) => self.tc.app(term, &args),
                if self.passes((name, share), goal, has, tried)? == Ended::BrokeOff {
                inner.unwrap_or_else(|| m.quote_at(cx, it.0.val, it.1))
                let no = call.refusal(goal, &tried);
                match call.before_refusing(goal, &mut tried)? {
                of,
                Of::APart {
                own && self.rules.search.met.second_fit && (under_binders || ended == Ended::Fits);
                return Err(Done::Found((proof, "")));
                return Ok(());
                self.gives(Some(share));
                Some((ended, unknowns)) if tried.bound.is_none() => {
                Some((Ended::BrokeOff, _)) => (tried.cut_short, tried.goes_on) = (true, false),
                tc.note(tc.at, "stands-where-others-may-unfold", Vec::new());
                tried.has = has;
                true => self.rules.search.met.path,
                }
                }
                }
                }
            && matches!(
            && self.fitting(goal, tried, true).is_empty();
            && self.has_parts(goal)
            ("a_function", a_function.unwrap_or(Part::Absent)),
            ("broke_off_after", after.unwrap_or(Part::Absent)),
            ("ended", ended.map_or(Part::Absent, |it| it.part(share))),
            ("not_looked_into", missed.told(cx)),
            ("tried", Part::Number(it.tried as i128)),
            ("walk_stopped_at", stopped.map_or(Part::Absent, Part::Word)),
            ("yielded", Part::Number(yielded as i128)),
            )
            ..Means::default()
            ..Met::default()
            ..plain
            .puts_at_hand(std::mem::take(&mut self.kept.aside));
            _ => Part::Word("FoundNothing"),
            _ if self.rules.gave_up => Ended::BrokeOff,
            asked: Default::default(),
            AtHand::Facts => {}
            AtHand::Fields => self.kept.aside = self.rules.takes_back_from(fields),
            AtHand::Listed => self.kept.aside = self.rules.takes_back_from(0),
            depth,
            Ended::BrokeOff => Part::Form("BrokeOff", vec![("after", Part::Number(share.into()))]),
            Err(mut tried) => {
            fits,
            has.congruence = congruence;
            has.records = !tried.records_broke_off;
            has.records = true;
            has_a_list: given.list.is_some(),
            if ended == Ended::BrokeOff {
            if let Some(proof) = self.rewrites_by_eta_too(goal, has, share)? {
            if tc.stands.unfoldable {
            if wanted && self.applies_rules() {
            kept: Kept::default(),
            let (cx, m) = (self.tc.cx, &mut *self.tc.m);
            let (depth, most) = (self.depth, self.share(FACTS) as usize);
            let args = Vec::from_iter(args.iter().zip(inner).map(read));
            let came = self.by_an_empty_type(goal, &mut tried.passes)?;
            let ended = self.passes(("BuildingRecords", share), goal, has, tried)?;
            let ended = self.passes(("UnderBinders", share), goal, plain, tried)?;
            let ended = self.tries(goal, has, tried)?;
            let for_a_test = self.tc.looks.for_a_test(ForATest::StepsForRecords);
            let read = |(it, inner): (&(Proof, Val), Option<Tm>)| {
            let wanted = match congruence {
            list: &list,
            match came.map_or_else(Ok, |it| Err(Done::Found(it)))? {
            match head {
            missed.cut = Cut::No;
            None => Ended::EveryWay,
            Ok(found) => found,
            parts,
            parts_have: (0, None),
            refl,
            return known;
            return None;
            return Ok(());
            return Ok(());
            return Ok(Made::of(it));
            rules: list.rules(),
            self.asks_grind_for(goal, tried)?;
            self.doing("search-asks-the-closure", goal, tried);
            self.doing("search-looks-for-an-empty-type", goal, tried);
            self.gives(Some(for_a_test.unwrap_or(share)));
            self.gives(Some(share));
            self.gives(Some(share));
            self.has_rewritten(came.is_ok());
            self.kept.aside.clear();
            self.kept.fields = Some(self.seeker().lays_out_fields());
            self.puts(AtHand::Fields);
            self.puts(AtHand::Fields);
            self.puts(AtHand::Listed);
            self.rules.rewrites = false;
            self.rules.rounds.second = false;
            self.rules.rounds.second = true;
            self.rules.search.table = Default::default();
            self.seeker().runs_forward(depth, most)
            self.tries(goal, unknowns, tried)?;
            Some("Depth") if tried.met().is_none() => tried.bound = Some(Bound::Depth),
            Some("Depth") | None => {}
            Some(_) => tried.cut_short = true,
            Some(false) => Ended::Depth,
            Some(true) => Ended::Fits,
            tc,
            tried.at_hand = AtHand::Facts;
            tried.bound = Some(Bound::Count(false));
            tried.cut_short = true;
            tried.cut_short |= self.a_rewriting_was_stopped();
            tried.goes_on = short || tried.records_broke_off;
            tried.has = has;
            tried.has = has;
            tried.has.records &= !short;
            tried.has.unknowns |= yielded > 0;
            tried.passes.push(Part::Word("WithFieldsAndUnknowns"));
            tried.passes.push(Part::Word("WithUnknowns"));
            tried.passes.push(self.rewriting_pass(ended, share));
            tried.passes[at] = self.with_fields(tried, with_fields);
            tried.reads_under_binders = !under_binders;
            tried.records_broke_off = ended == Ended::BrokeOff;
            tried.rewriting_fits = self.rewrote_the_goal();
            tried.rewrote = Some((tried.passes.len(), ended));
            tried.second_fit_ran_out =
            under_binders = ended == Ended::BrokeOff;
            unknowns: true,
            unknowns: true,
            with_fields = self.tries(goal, unknowns, tried)? == Ended::BrokeOff;
            }
            }
            }
            }
            }
            }
            }
            };
            };
        && !tc.read_by_others();
        && tc.m.open_blanks() == [0; 2]
        && tc.options[0] > 0
        && tc.options[1] > 0
        &mut self,
        &mut self,
        (has, share): (Means, u64),
        (has.records, has.any_premise) = (true, true);
        (name, share): (&'static str, u64),
        (rules.search.own, rules.search.listed) = (true, self.list.givens.len());
        (self.rules.gave_up, self.rules.spent) = (false, false);
        (self.rules.has.facts.iter().filter(yields)).for_each(|it| it.fitted.set(true));
        (self.rules.left, self.rules.spent) = ((depth, self.fits), false);
        (self.rules.rounds.left_open, self.rules.rounds.second) = (false, false);
        (tried.passes).push(Part::Form(name, vec![("ended", ended.part(share))]));
        (tried.ran_to_the_end, tried.goes_on) = (true, true);
        // (a lemma that has yielded a fact has served, at each part)
        // (a walk that ran out of steps is made anew at the next goal, and the table knows givens by their places)
        // (at `fits 0` it is not asked, and that is a bound to tell)
        // (the walk has spent the search's steps, and that is told once)
        // (what `refl` could settle is asked for at the end of the attempt)
        /// by itself, before it was searched for as a part
        /// how many levels of parts are left to it
        /// it or a part around it had one, so the steps of the parts do not bind it
        ];
        ];
        call.notes(found, proof);
        call.notes_of_rewriting(false);
        call.puts(AtHand::Facts);
        call.rules = call.fresh_rules();
        determined(tc, "search-goal-is-not-determined")?;
        Done::Refused(no)
        for (name, congruence) in [("EveryPremise", false), ("Congruence", true)] {
        found.map_or(Ok(()), |it| Err(Done::Found(it)))
        free: bool,
        goal: Val,
        goal: Val,
        had_a_proof: bool,
        if any_field && !with_fields && self.rules.search.met.passed_over {
        if broke_off && missed.cut == Cut::Steps {
        if broke_off {
        if broke_off || tried.records_broke_off || short {
        if let Some(&known) = known.get(&k) {
        if let Some(it) = at_once(tc, &given) {
        if own && self.grind_is_early(goal) {
        if own {
        if own {
        if self.begins_to_rewrite() {
        if self.fits == 0 && !self.list.arith.is_empty() && tried.met().is_none() {
        if self.kept.fields.is_none() {
        if self.kept.yielded.is_none() {
        if self.rules.rewrites {
        if self.rules.rounds.left_open {
        if self.rules.search.met.passed_over {
        if self.rules.search.met.record {
        it
        it => it.min(u32::MAX.into()) as u32,
        it if k > 0 && it == OPTIONS[k] => tc.more(it) as u32,
        known.insert(k, it);
        let (at, told) = (tried.passes.len(), self.with_fields(tried, with_fields));
        let (cx, goal) = (tc.cx, tc.goal);
        let (cx, it) = (self.tc.cx, self.kept.fields.as_ref().expect("walked"));
        let (head, args, handed) = (*head, args.clone(), state.handed.contains(&k));
        let (share, plain) = (self.share(SHARE), Means::default());
        let (yielded, stopped) = self.kept.yielded.unwrap_or_else(|| {
        let a_function = (it.a_function.filter(|_| !broke_off)).map(|it| Part::Val(cx, it));
        let after = broke_off.then(|| Part::Number(self.share(SHARE).into()));
        let any_field = self.kept.fields.as_ref().is_some_and(|it| it.tried > 0);
        let began = self.tc.steps();
        let broke_off = ended == Some(Ended::BrokeOff);
        let broke_off = forward && self.goes_forward(goal, (has, share), tried)? || broke_off;
        let By::Made(k) = by else { return None };
        let came = self.searches(goal, self.depth, may)?;
        let came = self.seeker().deepens(goal, depth)?;
        let came = self.whole_or_by_parts(goal, Of::TheCall)?;
        let cx = self.tc.cx;
        let ended = (yielded > 0).then(|| self.tries(goal, has, tried));
        let ended = came.map_or_else(Ok, |proof| Err(Done::Found((proof, ""))))?;
        let ended = ended.transpose()?;
        let ended = self.tries(goal, may, tried)?;
        let fields = self.kept.fields.as_ref().map_or(0, |it| it.tried);
        let forward = self.applies_rules() && (short || !tried.records_broke_off);
        let found = match call.attempt(goal)? {
        let found = self.asks_grind(goal, &mut tried.passes)?;
        let found = self.asks_omega(goal, &mut tried.passes)?;
        let found = self.asks_the_closure(goal, &mut tried.passes);
        let from = self.tc.steps();
        let handed = call.as_handed(found.0.by, &mut Map::default());
        let inner = Vec::from_iter(args.iter().map(inner));
        let inner = |it: &(Proof, Val)| parts.then(|| self.as_handed(it.0.by, known))?;
        let it = (handed && (!parts || inner.iter().any(Option::is_some))).then(|| {
        let list = List::read(tc, &given, false)?;
        let made = &self.rules.search.beside;
        let Making::Applied((head, _), args, _) = &state.makings[k] else {
        let mut call = Call {
        let mut has = Means {
        let mut missed = it.missed.clone();
        let mut rules = self.list.rules();
        let mut under_binders = false;
        let mut with_fields = any_field && self.tries(goal, plain, tried)? == Ended::BrokeOff;
        let next = self.rules.search.makings.len();
        let parts = handed && matches!(head, Head::Body(_));
        let proof = handed.unwrap_or_else(|| call.tc.m.quote_at(cx, found.0.val, goal));
        let refl = self.rules.search.met.refl;
        let share = self.share(if short { SHORT } else { SHARE });
        let short = !broke_off
        let Some(broke_off) = self.first_means(goal, of == Of::TheCall, tried)? else {
        let state = &self.rules.search;
        let told = tried.passes.len();
        let told = vec![
        let told: Fields = vec![
        let unknowns = Means {
        let was = self.tc.doing.clone();
        let yields = |it: &&crate::rules::Fact| made.iter().any(|b| b.made_by == Some(it.of.entry));
        levels: u32,
        match bound {
        match it {
        match self {
        match stopped {
        may: Means,
        of * u64::from(self.fits).clamp(100, 1_000) / 1_000
        Ok((!with_fields).then_some(under_binders))
        Ok(())
        Ok(())
        Ok(broke_off)
        Ok(came)
        Ok(came.map_err(|bound| self.ended(bound)))
        Ok(ended)
        Ok(Made::of(call.with_the_lets(proof)))
        Ok(tried.notes(ended, may.unknowns))
        Part::Form("WithFields", told)
        rules
        rules.late = Some(Default::default());
        Seeker::new(self.tc, &mut self.rules, cx)
        self.asked(tried, found)
        self.asked(tried, found)?;
        self.asked(tried, found)?;
        self.depth > 0 && self.fits > 0
        self.gives(None);
        self.gives(Some(share));
        self.gives(Some(share));
        self.gives(Some(share));
        self.kept = Kept::default();
        self.kept.began += self.tc.steps().saturating_sub(from);
        self.kept.began = began;
        self.kept.yielded = (stopped != Some("Steps")).then_some((yielded, stopped));
        self.puts(AtHand::Facts);
        self.puts(AtHand::Facts);
        self.puts(AtHand::Fields);
        self.puts(AtHand::Listed);
        self.puts(tried.at_hand);
        self.rules
        self.rules.give_up_at = steps.map_or(u64::MAX / 2, |it| self.tc.steps() + it);
        self.rules.rewrites = false;
        self.rules.search.handed.insert(next);
        self.rules.search.may = may;
        self.rules.search.met = Met {
        self.seeker().keep(val, making)
        self.tc.doing = was;
        self.tc.m.deeper();
        self.tries(goal, plain, tried)?;
        tried.at_hand = AtHand::Fields;
        tried.counted_twice |= ended == Ended::Fits && self.rules.search.met.listed_twice;
        tried.cut_short |= it.missed.cut != Cut::No;
        tried.cut_short |= std::mem::take(&mut self.asked.cut);
        tried.grind_ran_on |= std::mem::take(&mut self.asked.grind_ran_on);
        tried.grind_refused = tried.passes.len() > told;
        tried.has.unknowns = self.rules.search.met.passed_over;
        tried.passes.push(Part::Form("Forward", told));
        tried.passes.push(told);
        tried: &mut Tried,
        tried: &mut Tried,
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
        } else {
        });
        });
        };
        };
        };
        };
        };
        };
        };
    #[default]
    ) -> GoesOn<bool> {
    ) -> GoesOn<Ended> {
    // (more than the default is given by a second course of the call, through `Tc::more`)
    /// `bound` is as `Seeker::deepens` tells it.
    /// A bound of 0 lets no lemma be applied.
    /// A search of the goal's course, until the step that `gives` has set. It notes its bound.
    /// A share of steps or a count, lowered in proportion to `fits` below 1,000, to a tenth at most.
    /// All that is tried before the later searches, on `self.rules` as they are handed in.
    /// As a finding's `Ended`.
    /// Facts are made forward, and a search is made with them, on one share. Whether it has broken off.
    /// For an attempt of its own.
    /// From now on a search breaks off after so many steps.
    /// Keeps the making of a proof by another tactic, by an empty type or by parts.
    /// Leaves so much among the givens, and puts the other fields and made facts aside.
    /// One search, with all of `fits`, until the step that `gives` has set.
    /// Takes over what the tactic that was asked has come to.
    /// The closure, and at the call's own goal a proof of an empty type.
    /// the fields and made facts that are not at hand
    /// The means at a goal, in order, up to rewriting.
    /// The means up to fields and unknowns together. Whether the search under binders has broken off; none if one with the fields has.
    /// The pass with the fields, for a refusal.
    /// The same, told as the pass `name`, which had `share`.
    /// the step at which the attempt began, plus the steps of `grind` since
    /// the steps that the parts may take, and the count, without `omega`'s, at which the first began
    /// What another tactic has written is handed on as it is, also as a part. None: the proof holds no such term.
    APart {
    aside: Vec<(Term, Beside)>,
    BrokeOff,
    Depth,
    EveryWay,
    Facts,
    Fields,
    fields: Option<Walked>,
    Fits,
    fn as_handed(&mut self, by: By, known: &mut Map<usize, Option<Tm>>) -> Option<Tm> {
    fn asked(&mut self, tried: &mut Tried, found: Option<Found>) -> GoesOn {
    fn first_means(&mut self, goal: Val, own: bool, tried: &mut Tried) -> GoesOn<Option<bool>> {
    fn from(no: Box<No>) -> Done {
    fn goes_forward(
    fn passes(
    fn tries(&mut self, goal: Val, may: Means, tried: &mut Tried) -> GoesOn<Ended> {
    fn with_fields(&self, tried: &mut Tried, broke_off: bool) -> Part {
    Found(Found),
    let (.., labels) = tc.m.record_fields(head).filter(|it| it.1.is_empty())?;
    let (doing, steps) = (list.into_iter().collect(), tc.options[3]);
    let [depth, fits, parts] = [0, 1, 2].map(bound);
    let a_name = |it: &crate::list::Entry| !it.back && matches!(it.is, Is::Name(_));
    let bound = |k: usize| match tc.options[k] {
    let head = may.then(|| tc.m.force(tc.goal))?;
    let list = given.list_text.map(|it| ("list", quoted(it)));
    let may = given.list.iter().flatten().all(a_name)
    let steps = steps.min(OPTIONS[3]);
    Listed,
    pub asked: super::others::Asked,
    pub began: u64,
    pub depth: u32,
    pub fits: u32,
    pub fn applies_rules(&self) -> bool {
    pub fn asks_grind_for(&mut self, goal: Val, tried: &mut Tried) -> GoesOn {
    pub fn attempt(&mut self, goal: Val) -> Res<Result<Found, Tried>> {
    pub fn ended(&self, bound: Option<bool>) -> Ended {
    pub fn fresh_rules(&self) -> Rules {
    pub fn gives(&mut self, steps: Option<u64>) {
    pub fn hands(&mut self, val: Val, making: Making) -> Proof {
    pub fn last_means(&mut self, goal: Val, own: bool, tried: &mut Tried) -> GoesOn {
    pub fn means(&mut self, goal: Val, of: Of, tried: &mut Tried) -> GoesOn {
    pub fn part(self, share: u64) -> Part {
    pub fn puts(&mut self, it: AtHand) {
    pub fn searches(&mut self, goal: Val, depth: u32, may: Means) -> Res<Result<Proof, Ended>> {
    pub fn seeker(&mut self) -> Seeker<'_, 'a, 'h> {
    pub fn share(&self, of: u64) -> u64 {
    pub has_a_list: bool,
    pub kept: Kept,
    pub list: &'c List,
    pub parts: u32,
    pub parts_have: (u64, Option<u64>),
    pub rules: Rules,
    pub tc: &'c mut Tc<'a, 'h>,
    Refused(Box<No>),
    Some(tc.mk(Node::Rec(labels, &[])))
    tc.doing = Part::Form("search-proves", doing);
    tc.under_the_ceiling(steps, |tc| {
    TheCall,
    yielded: Option<Yielded>,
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
    })
    },
    };
#[derive(Clone, Copy, PartialEq)]
#[derive(Clone, Copy, PartialEq)]
#[derive(Clone, Copy, PartialEq, Default)]
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The order of the means at a goal: a call that a cheap one proves pays for nothing later.
/// `Ok`: there is no proof yet.
/// A call of `search`. `rules` and `kept` are those of the attempt under way.
/// A first attempt, and before a refusal the later ones.
/// A proof, and the means that gave it, as the note on it says: `Omega`, `Grind`, `Closure`, `AnEmptyType`, `ItsParts`, or none.
/// How a search ended that found no proof.
/// How far the givens go: each takes in those before it.
/// How many facts are made forward, at most.
/// The element of a record type with no field, where no entry of the list has to be read and no other element can be meant.
/// The same for building records and for going forward, at a part that is soon split further.
/// The steps that each search has, beginning with the one that has the fields.
/// What ends the course at a goal before its last means.
/// What the goals of one attempt share.
/// Whose goal it is.
const FACTS: u64 = 64;
const SHORT: u64 = 10_000;
fn at_once(tc: &mut Tc, given: &Given) -> Option<Tm> {
impl Call<'_, '_, '_> {
impl Ended {
impl From<Box<No>> for Done {
impl<'a, 'h> Call<'_, 'a, 'h> {
pub fn search(tc: &mut Tc, given: Given) -> Res<Made> {
pub(super) const SHARE: u64 = 1_000_000;
pub(super) enum AtHand {
pub(super) enum Done {
pub(super) enum Ended {
pub(super) enum Of {
pub(super) struct Call<'c, 'a, 'h> {
pub(super) struct Kept {
pub(super) type Found = (Proof, &'static str);
pub(super) type GoesOn<T = ()> = Result<T, Done>;
use antt_tree::looks::ForATest;
use antt_values::{Map, Node, Tm, Val};
use crate::fields::Cut;
use crate::list::Is;
use crate::no::{Fields, No, Part};
use crate::rules::{Given as Term, Rules, quoted};
use crate::{Given, Made, Res, Tc};
use super::forward::{Walked, Yielded};
use super::proof::{Beside, By, Head, Making, Proof};
use super::seeker::Seeker;
use super::words::{Bound, Tried};
use super::{List, Means, Met, OPTIONS, determined};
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
