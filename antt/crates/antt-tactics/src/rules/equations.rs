






















                        fitted: Rc::default(),
                        heads: Rc::default(),
                        of,
                        proves: end,
                    continue;
                    facts.push(Fact {
                    let entry = it.entry;
                    of.settled_by.extend(given);
                    passed.get_or_insert(NoEquation { entry, why });
                    proving.extend(proves.then_some((equations.len(), facts.len())));
                    unfit.push((NoEquation { entry, why }, it.back));
                    || it.heads.last == Last::UnderAProjection && !it.in_brackets.is_empty()
                    });
                ..Known::default()
                equations.extend(others.by_ref().take(at - placed));
                equations.push(Equation::new(tc, of.clone(), false, Gives::Proof, sides));
                Err(_) if rules.listed[it.entry].by.is_some() => {}
                Err(why @ Unfit::Bare(is)) if is == CONVERSE || !it.back && given.is_some() => {
                Err(why) => return Err(NoEquation { entry, why }),
                Err(why) => {
                lasts_may_fit(it.heads.last, place.last)
                let sides = [*proves, Val::NONE, Val::NONE];
                None => self.every || its.under == place.under,
                of.by_def.entry(d).or_default().push(n);
                of.premise = fact.of.premise.clone();
                Ok(it) => equations.push(it),
                Ok(one) => all.push(one),
                permutes: crate::simp::apply::permutes(tc, self).into(),
                placed = at;
                Some(late) => !all.contains(&n) && its.may_fit_late(tc, place) && late(),
                Taken::Equation { given } => given,
                Taken::Fact { given, proves } => {
                }
                }
                }
            (_, Lemma::Con(_)) => "AConstructor",
            (Gives::Iff, (a, b, Val::NONE))
            (Gives::Iff, _) => CONVERSE,
            (Gives::Path, false) => Round::Unmarked,
            (Gives::Path, true) => Round::Marked,
            (of.eliminated).extend((it.heads.last == Last::Eliminated).then_some(n));
            ..self.clone()
            // (an instance that is looked up may unfold to anything)
            // (so that the premises are worked out once)
            _ => "ADefinitionOrATerm",
            _ => Round::Iff,
            all.extend((index.all.iter()).filter(|n| !index.eliminated.contains(n)));
            all.extend(may.then_some(n));
            back,
            continue;
            continue;
            false => Rc::new(Known {
            false => tc.heads(Some(&of.open), from),
            for &d in &it.heads.defs {
            from,
            from,
            gives,
            heads,
            heads: tc.heads(Some(&of.open), from),
            if let Some(fact) = rules.has.facts.iter().find(same).filter(|_| of.is_plain()) {
            if may_become_unit(tc, of, *proves) {
            in_brackets: those_in_brackets(&of.args, &of.in_brackets),
            known,
            known: Rc::default(),
            let (a, b) = tc.converse(tc.cx, head).ok_or(Unfit::NoEnds)?;
            let entry = it.entry;
            let Fact { of, proves, .. } = &facts[n];
            let given = match it.taken {
            let its = &self.all[n].heads;
            let may = match late {
            let may = |it: &Equation| {
            let of = &mut index[it.round() as usize];
            let one = equation(tc, (of, end), it.back);
            let same = |fact: &&Fact| fact.of.lemma == of.lemma && fact.of.is_plain();
            match equation(tc, (of, end), it.back) {
            match one.and_then(|one| unshown(tc, &one, rules).map_or(Ok(one), Err)) {
            of,
            of,
            of.all.push(n);
            Rc::from_iter(index.all.iter().copied().filter(|&n| may(&self.all[n])))
            return Some(Unfit::Unshown(binder(tc, &it.of, k), late));
            shown.unread && (beneath.get_or_insert_with(read).iter()).any(|it| it.0 == var.key);
            tc.m.meter.tick(index.all.len() as u64 / 64);
            to,
            to,
            true => self.heads.clone(),
            true => self.known.clone(),
            ty,
            ty,
            }
            }
            }
            }
            }
            }),
            };
            };
            };
        !self.index[round as usize].all.is_empty()
        && !matches!(tc.m.view(head), View::Data(d, ..) if tc.m.data(d).cons.is_empty())
        && !of.shown_in(tc, proves).terms.is_empty()
        &self,
        &self.all
        (place, stuck_call): (&Heads, bool),
        // (whether it permutes goes by the equation as the call has it)
        _ => {
        all
        all.dedup();
        all.extend(by_def.flatten());
        all.sort_unstable();
        Equation {
        Equation {
        Equations { all, index, every }
        equations.extend(others);
        for &n in index.eliminated.iter().filter(|_| !stuck_call) {
        for (at, n) in proving {
        for (mut of, end) in copies(tc, (&it, laid), (givens, &records), at_need) {
        for (mut of, end) in copies(tc, (&it, laid), (givens, &records), false) {
        for (n, it) in all.iter().enumerate() {
        if !(late && rules.reads_late()) {
        if !matches!(tc.m.view(end), View::Ext(1, ..)) {
        if self.every {
        if told || it.of.premise(tc).get(k) == Some(&true) {
        late: Option<&dyn Fn() -> bool>,
        let (mut others, mut placed) = (std::mem::take(&mut equations).into_iter(), 0);
        let (under, i) = tc.m.assume(tc.cx, Val::INTERVAL);
        let [from, to, ty] = [self.from, self.to, self.ty].map(|it| tc.m.subst(it, face));
        let Arg::Open(var) = arg else { continue };
        let at = tc.m.run_of(&[i]);
        let at_i = tc.m.family(path, at);
        let by_def = place.defs.iter().filter_map(|d| index.by_def.get(d));
        let by_last = || {
        let end = tc.m.force(laid.1);
        let every = tc.looks.for_a_test(ForATest::EveryEquation).is_some();
        let heads = match from == self.from {
        let index = &self.index[round as usize];
        let known = match [from, to] == [self.from, self.to] || self.gives == Gives::Proof {
        let laid = tc.open_some(it.ty, &[], usize::MAX);
        let late =
        let mut all = known.entry(place.last).or_insert_with(by_last).to_vec();
        let mut index = <[Index; 3]>::default();
        let mut known = index.by_last.borrow_mut();
        let of = self.of.under(tc, face);
        let read = || tc.beneath(cx, vars, (it.from, side), &shown).0;
        let told = shown.of(var.key).or(it.of.proposed[k]).is_some();
        match (self.gives, self.back) {
        return Err(Unfit::Bare(match (gives, &it.of.lemma) {
        return Err(Unfit::LineVaries);
        return false;
        round: Round,
        tc.m.conv_ty(under.depth as usize, at_i, at_0)
        tc: &mut Tc,
        View::Ext(..) => (Gives::Path, tc.ends(head).ok_or(Unfit::NoEnds)?),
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
        }));
        };
        };
        };
    !matches!(tc.m.view(head), View::Type(_) | View::Var(_))
    !tc.m.terms.mentions(family, 0, 1) || {
    (all, unfit)
    ) -> Vec<usize> {
    // the facts that may turn their statements into `Unit`, each with the number of equations before it
    /// `late`, for `search`: whether late fits count, which is asked only if an equation could fit no other way.
    /// a pair of converse functions
    /// a proof of the side that is found, for which `Unit` is put
    /// for a test, the index is set aside
    /// for each last form that a place has had, those that may fit by it alone
    /// marked `←`
    /// of `from`
    /// of each round
    /// The numbers, ascending, of the equations of the round that may fit a place with these heads. `stuck_call`: as `walk::Here` has it.
    /// the open arguments in `⦃ ⦄`
    /// The round that tries it.
    /// The side that is found and the other, over `of.open`. A proof has `NONE` for the other.
    /// the type of both; `NONE` unless it gives a path
    /// those that give no path
    /// those whose side eliminates a variable
    /// Whether the round has an equation.
    /// without and with function parts
    all: Vec<Equation>,
    all: Vec<usize>,
    at_need: bool,
    by_def: Map<DefId, Vec<usize>>,
    by_last: RefCell<Map<Last, Rc<[usize]>>>,
    eliminated: Vec<usize>,
    every: bool,
    fn deref(&self) -> &[Equation] {
    fn new(tc: &mut Tc, of: Copied, back: bool, gives: Gives, [from, to, ty]: [Val; 3]) -> Self {
    fn round(&self) -> Round {
    for (it, laid) in heads {
    for (k, arg) in it.of.args.iter().enumerate() {
    for it in kept {
    givens: &[Given],
    heads: Vec<(Unopened, Laid)>,
    if equations.iter().any(|it| it.gives == Gives::Iff) {
    if gives == Gives::Path && !is_constant(tc, head, ty) {
    if it.heads.last == Last::Any && it.heads.defs.is_empty() {
    Iff,
    Iff,
    index: [Index; 3],
    kept: Vec<Unopened>,
    let (a, b, ty) = tc.ends(end)?;
    let (cx, end) = tc.under_its_arguments(tc.cx, it.of.whole, &it.of.settled);
    let (gives, (a, b, ty)) = match tc.m.view(head) {
    let (mut all, mut unfit) = (Vec::new(), Vec::new());
    let (mut equations, mut facts, mut passed) = (Vec::new(), Vec::new(), None);
    let (side, vars) = (if it.back { b } else { a }, it.of.vars(false));
    let [from, to] = if back { [b, a] } else { [a, b] };
    let givens = &rules.has.givens;
    let head = tc.m.force(end);
    let head = tc.m.force(proves);
    let it = Equation::new(tc, of, back, gives, [from, to, ty]);
    let mut beneath = None;
    let mut proving = Vec::new();
    let pi = tc.term_pi(rest);
    let records = at_records(tc, givens);
    let records = at_records(tc, givens);
    let rest = tc.open_some(of.whole, &of.settled, k).1;
    let shown = shown.unwrap_or_default();
    let shown = tc.candidate(cx, vars, (it.from, it.ty), (side, Some(ty)));
    let View::Ext(_, family, _) = tc.m.view(path) else {
    Marked,
    None
    Ok((equations, facts, passed))
    Ok(it)
    Path,
    pi.map_or(Name(0), |it| tc.m.terms.binder(tc.m.text_in(it.1)))
    Proof,
    pub back: bool,
    pub congruence: OnceCell<Option<crate::iff::Congruence>>,
    pub fn has(&self, round: Round) -> bool {
    pub fn may_fit(
    pub fn new(tc: &mut Tc, all: Vec<Equation>) -> Equations {
    pub from: Val,
    pub gives: Gives,
    pub heads: Heads,
    pub in_brackets: Vec<Key>,
    pub known: Rc<Known>,
    pub nests: [OnceCell<bool>; 2],
    pub of: Copied,
    pub permutes: OnceCell<bool>,
    pub to: Val,
    pub ty: Val,
    pub(super) fn under(&self, tc: &mut Tc, face: Subst) -> Equation {
    rules: &Rules,
    tc: &mut Tc,
    tc: &mut Tc,
    type Target = [Equation];
    Unmarked,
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
    };
    };
#[derive(Clone)]
#[derive(Clone, Copy, PartialEq)]
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
#[derive(Default)]
#[derive(Default)]
#[derive(Default)]
) -> (Vec<Equation>, Vec<(NoEquation, bool)>) {
) -> Result<Opened, NoEquation> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Lemmas as equations and facts, and the index by which a place finds the equations that may fit it.
/// All lists are ascending.
/// An argument that no place tells, and that is no premise.
/// The copy, whose type ends in `end`, as an equation.
/// The equations in the list's order, with an index by heads.
/// The name by which the lemma binds argument `k`.
/// What a step by an equation gives.
/// What is worked out of an equation when it is first asked.
/// Whether a fact's conclusion shows some argument, and is no universe, variable or empty type.
/// Whether the line of a path type, in head form, is one type all along.
/// Which equations a round tries.
const CONVERSE: &str = "ConverseFunctions";
fn binder(tc: &mut Tc, of: &Copied, k: usize) -> Name {
fn equation(tc: &mut Tc, (of, end): (Copied, Val), back: bool) -> Result<Equation, Unfit> {
fn is_constant(tc: &mut Tc, path: Val, at_0: Val) -> bool {
fn may_become_unit(tc: &mut Tc, of: &Copied, proves: Val) -> bool {
fn unshown(tc: &mut Tc, it: &Equation, rules: &Rules) -> Option<Unfit> {
impl Equation {
impl Equations {
impl std::ops::Deref for Equations {
pub enum Gives {
pub enum Round {
pub fn for_a_search(
pub fn opened(
pub struct Equation {
pub struct Equations {
pub struct Known {
struct Index {
use antt_tree::looks::ForATest;
use antt_values::{DefId, Map, Name, Subst, Val, View};
use crate::added::*;
use crate::lemma::{Arg, Lemma, those_in_brackets};
use crate::matcher::{Heads, Key, Last, lasts_may_fit};
use crate::tc::Tc;
use std::cell::{OnceCell, RefCell};
use std::rc::Rc;
use super::copies::{Laid, at_records, copies};
use super::{Copied, Fact, Given, NoEquation, Opened, Rules, Taken, Unfit, Unopened};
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
