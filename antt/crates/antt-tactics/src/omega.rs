












                None
                self.tc.doing = doing;
                self.tc.notes.truncate(notes);
            (Err(stopped), _) => stopped.go_on(),
            (Err(Stopped::Broke), 0) => {
            (Ok(done), _) => done,
            (Ok(None), _) => antt_values::limit::limit(Limit::Nesting),
            [call.later.lemmas, call.later.functions],
            a_function_may_turn,
            bases,
            call.later.by_lemmas,
            cx,
            for_search,
            give_up_at: u64::MAX,
            goal,
            hand,
            kit,
            known,
            large,
            later,
            lemmas(call.tc)
            lemmas,
            list,
            listed,
            place,
            plans,
            proofs,
            proved,
            self.give_up_at = 0;
            Stopped::Broke.go_on()
            tc,
            Vec::new()
            }
        (
        ) = (left, true);
        [(FOR_LEMMAS, spent[0]), (FUNCTIONS, spent[1])].map(|it| share(it.0).saturating_sub(it.1));
        Call {
        call.all_passes()
        call.pass()
        call.take_functions(all);
        call.take_values(listed);
        call.tc.doing = told::doing(&mut call);
        Err(no) => Closed::Refused(no),
        Err(no) if no.code == told::NOT_READ => Closed::NotRead,
        if self.give_up_at != u64::MAX && self.tc.steps() > self.give_up_at {
        let (doing, notes) = (self.tc.doing.clone(), self.tc.notes.len());
        let (known, proofs, lemmas, list, listed, hand) = Default::default();
        let (place, plans, later, a_function_may_turn, large, proved, bases) = Default::default();
        let all = if left[0] > 0 {
        let done = antt_values::view::catch(self, |it| it.tc.m, work);
        let kit = kit::Kit::of(tc, pieces)?;
        let no = told::no(Class::EntryUnusable, "omega-mark-on-an-entry", it.at);
        let work = |it: &mut Self| crate::tc::not_too_deep(it, |it| it.tc, work);
        let written = tc.first_open(cx, goal).map(|_| tc.m.quote(cx, goal));
        match (done, std::mem::replace(&mut self.give_up_at, u64::MAX)) {
        None => return Ok(Closed::GaveUp(share(SHARE))),
        Ok(proof) => Closed::Proof(proof),
        resume_unwind(stop)
        return Err(no.with("entry", Part::Text(it.whole)));
        return Err(told::not_determined(tc, (goal, "the goal", tc.at), open));
        return Ok(Closed::NotRead);
        self.give_up_at = self.tc.steps() + steps;
        Some(Call::new(tc, kit, at, true))
        Some(Err(no)) => no,
        Some(Err(no)) if no.code == told::TOO_MANY_PARTS => return Ok(Closed::Refused(no)),
        Some(Ok(proof)) => return Ok(Closed::Proof(proof)),
        tc.m.first_in_term(written?)
        }
        }
        }
        } else {
        };
    (call.later.lemmas, call.later.by_lemmas) = (FOR_LEMMAS, true);
    (call.later.lemmas, call.later.by_lemmas) = (u64::MAX, true);
    (call.later.past, call.later.functions) = (PAST, FUNCTIONS);
    (pieces, fits): (&[kit::Piece], u64),
    // (a hole behind a `let` has a name)
    /// a field that the look for such a function did not enter
    /// a part was not read in which a function at hand may end
    /// By context and statement: the proofs; and by the reading and whether the counts were on, what came of the first means.
    /// It unwinds as a fault does, with a mark: a limit would be taken for that of an allowance, or end the task.
    /// no goal for `omega`
    /// the count of steps past which a question of search's is given up
    /// the list's rules and lemmas, once they are read
    /// the share that ran out
    /// What `work` gives, unless it is seen to have passed these steps. One long computation is left to search, which says so.
    a_function_may_turn: bool,
    at: (Cx, Val),
    bases: Map<(Val, Val, u8, bool), Rc<means::Base>>,
    call.add_fields(cx, true, &mut laid);
    call.flag(&laid.items)
    call.take_functions(lemmas);
    call.take_the_list(others)?;
    call.take_values(listed);
    call.turn(&laid.items);
    cx: Cx,
    cx: Cx,
    fn keeps_to_its_share(&mut self) {
    fn new(tc: &'c mut Tc<'a, 'h>, kit: kit::Kit, (cx, goal): (Cx, Val), for_search: bool) -> Self {
    fn of_search(tc: &'c mut Tc<'a, 'h>, at: (Cx, Val), pieces: &[kit::Piece]) -> Option<Self> {
    fn on_a_share<T>(&mut self, steps: u64, work: impl FnOnce(&mut Self) -> T) -> Option<T> {
    for_search: bool,
    GaveUp(u64),
    give_up_at: u64,
    goal: Val,
    hand: hand::Hand,
    if let Some(it) = others.iter().find(|it| it.back) {
    if let Some(open) = hand::unknown(tc, cx, goal).or_else(|| shown(tc)) {
    kit: kit::Kit,
    known: read::Known,
    large: Option<(Cx, Val)>,
    later: Later,
    lemmas: &mut dyn FnMut(&mut Tc) -> Vec<Function>,
    lemmas: lemmas::Known,
    lemmas: Vec<Function>,
    let (cx, goal) = (tc.cx, tc.goal);
    let (pieces, others) = kit::apart(tc, given.list.into_iter().flatten().chain(given.own));
    let alone = |call: &mut Call| {
    let done = catch_unwind(AssertUnwindSafe(|| call.all_passes())).unwrap_or_else(|stop| {
    let first = match call.on_a_share(share(SHARE), alone) {
    let from = call.tc.steps();
    let functions = left[1] - call.later.functions.min(left[1]);
    let kit = kit.ok_or_else(|| told::no(Class::CallIllFormed, "omega-has-no-kit", tc.at))?;
    let kit = kit::Kit::of(tc, &pieces);
    let left =
    let mut call = Call::new(tc, kit, (cx, goal), false);
    let mut call = Call::of_search(tc, (cx, Val::NONE), pieces)?;
    let mut laid = call.laid_out(true);
    let proof = call.with_what_is_unread(done)?;
    let second = crate::tc::within(&mut call, |it| it.tc, left[0] + left[1], with_lemmas);
    let share = |n: u64| n * fits.clamp(100, 1000) / 1000;
    let shown = |tc: &mut Tc| {
    let Some(mut call) = Call::of_search(tc, at, pieces) else {
    let with_lemmas = |call: &mut Call| {
    list: Vec<list::Listed>,
    listed: &[(Val, Val)],
    listed: &[(Val, Val)],
    listed: Option<Rc<[Rc<rules::Lemma>]>>,
    NotRead,
    Ok(Made::of(proof))
    Ok(match second.unwrap_or(Err(first)) {
    pieces: &[kit::Piece],
    place: goal::Place,
    plans: goal::Plans,
    Proof(Tm),
    proofs: proof::Proofs,
    proved: Map<(Val, Val), Tm>,
    Refused(Box<No>),
    spent: &mut [u64; 2],
    spent[0] += (call.tc.steps() - from).saturating_sub(functions);
    spent[1] += functions;
    tc.doing = Part::Form("omega-solving", vec![("way", Part::List(Vec::new()))]);
    tc: &'c mut Tc<'a, 'h>,
    tc: &mut Tc,
    tc: &mut Tc,
    }
    }
    }
    }
    }
    }
    })
    });
    };
    };
    };
    };
    };
) -> Option<Val> {
) -> Res<Closed> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `omega` (s4 §4.13): linear arithmetic over the native numbers.
/// Advice for search's refusal: an equation with a flag at hand, like `t ≡ true`, of which nothing could be made, by its type.
/// fields; the second adds `lemmas`, which are dear to make, and the functions at hand. `spent` counts what second tries have taken
/// for the one and for the other.
/// Search asks for a proof of a type of a context. The first try goes by what is in reach, by `listed` (values with their types) and by
/// The steps that all questions of one search have for lemmas.
/// The tactic. It finds `arith` in its list, or among what the host hands over unlisted.
/// What [`closes`] comes to.
/// What one call, or one question of search's, works with.
/// What search grants for one goal. A goal with many parts has as much.
const FOR_LEMMAS: u64 = 2_000_000;
impl<'c, 'a, 'h> Call<'c, 'a, 'h> {
mod atoms;
mod forms;
mod goal;
mod hand;
mod lemmas;
mod list;
mod means;
mod proof;
mod read;
mod rules;
mod solve;
mod told;
pub const SHARE: u64 = 3_000_000;
pub enum Closed {
pub fn closes(
pub fn flag_advice(
pub fn omega(tc: &mut Tc, given: Given) -> Res<Made> {
pub mod kit;
pub mod write;
struct Call<'c, 'a, 'h> {
use antt_values::{Cx, Limit, Map, Stopped, Tm, Val};
use crate::list::Function;
use crate::no::{Class, Part};
use crate::{Given, Made, No, Res, Tc};
use means::{FUNCTIONS, Later, PAST};
use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};
use std::rc::Rc;
}
}
}
}
}
}
