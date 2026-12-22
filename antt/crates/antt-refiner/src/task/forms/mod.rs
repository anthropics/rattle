





















                (it.lists, it.tried, it.proves) = (lists, true, false)
                .all(|it| is_a_statement_at_sight(m, it.0.k, it.1))
                .iter()
                Err(its_type) => TypeMismatch::CapOfWhatIsOfNoCompositeType { its_type },
                Ok(undetermined) => TypeMismatch::CapOfWhatHasAnUnknownType { undetermined },
                return Ok(el.cap_of(cx, v.tm, head));
                return way;
                work.extend(seen.insert(kid).then_some((kid, depth + 1)))
            && !self.is_final(answer)
            && (!no.broke_off() || self.tasks.ceilings_passed.contains(&answer))
            && *self.decls.proves.get_or_insert_with(all)
            && is_a_statement_at_sight(self.m, cx.k, ty)
            && no.open.is_none()
            && no.says_little != No::STANDS
            (_, found) => found,
            (Err(late), Err(no)) if self.has_looked_in_vain(&no) => Err(late),
            (Err(late), Ok(_)) => Err(late),
            (self.tree).kids(t, |kid| {
            .at(el.tree.at(e)))
            .chain(entries.filter(|&t| !self.is_a_bare_name(t)))
            .collect()
            0 => met.cx,
            _ => unreachable!("a call"),
            Err(match el.open_or_shown(cx, ty) {
            if el.m.kind_of(head) == Some(Kind::HComType) {
            if t == part {
            let (v, ty) = el.unwrapped(cx, el.tree.at(u), v, ty)?;
            let head = el.m.former(ty);
            lists => self.with_standing(met.cx, |it| {
            return false;
            self.tree[t],
            Text::Call(call) => el.tactic_of(call).expect("it was met"),
            Text::Global(..) | Text::FromOutside(_) | Text::Con(_)
            typed
            way.push(t);
            way.truncate(depth);
            }
            }
            }
            }),
            });
        !self.sketch && self.tasks.for_now.contains_key(&answer)
        !typed.is_empty()
        (!self.tried).then_some(self.call)
        (last.map(|it| *it.0))
        (self.standing(cx).lists as usize).checked_sub(1)
        )
        let (m, typed) = (&mut *self.m, &self.decls.typed);
        let (mut way, mut work) = (Vec::new(), vec![(whole, 0)]);
        let (out, ty) = self.synth_cap(cx, e, call)?;
        let (v, ty) = self.taken_apart(cx, u)?;
        let all = || {
        let entries = met.listed().filter(|_| on_demand).map(|it| it.text);
        let last = written.filter(|it| matches!(it.1, Arg::Rest));
        let Matter::ByATactic { answer, .. } = found.matter else {
        let mut seen = antt_values::Set::default();
        let no = &self.tasks.nos[answer as usize].0;
        let on_demand = met.tactic(self).reads == antt_tree::call::Reads::OnDemand;
        let u = self.tree[self.tree[call].args][0];
        let written = self.tree[self.tree[met.call].args].iter().zip(&met.args);
        match (self.keep_trial(trial), found) {
        match el.tree[self.call] {
        match met.lists {
        matches!(
        no.looked
        self.at_the_head_of(cx, e, ty, move |el| {
        self.find_text(whole, |t| t == part).is_some()
        self.make_final(heard.answer);
        self.meet(cx, e, out, ty, goal)
        self.refused(met, heard)
        self.tasks.for_now.entry(answer).or_default();
        Vec::new()
        while let Some((t, depth)) = work.pop() {
        }
        }
        }
        }
        })
        };
        };
    /// a form had been lifted before it
    /// all text of the lists has to be read
    /// each entry, after how many others of the group and how many blanks; where the one began that is being read
    /// entries that a tactic which reads on demand has had checked, or that are passed over
    /// entries with no type of their own that it asked for, and that were read to their end but for a call that gave no term
    /// it might turn, but the row is in a proof
    /// Keeps the trial, which takes up what waited in it. Of two refusals the first is told, unless a term in reserve could have replaced it.
    /// recursive calls with a blank
    /// term 4 of R4.13.8 fails for an inner call
    /// the call was to be made; it is written in a row inside the row
    /// The no may turn, or a row or a try has stopped at it. Only the terms of a proof (R4.13.8) pass it.
    /// the notes of inner calls, which are told only if the lists matter
    /// the number of the entry of those lists
    /// the number under which the text is watched, if it may decide something that was open before it
    /// the outer call, where its row stands, and the row's goal, if that was closed and the call is tried
    /// The place in `State::lists` of the nearest lists around.
    /// The refusal is a tactic's no that a row would go past, at a ceiling only if one has.
    /// The refusal, which outside a sketch nothing goes past.
    /// The texts from `whole` down to `part`, if that stands in it.
    /// The texts that are not read before the task: the last terms, and the entries of a tactic that asks for them.
    /// The whole call's text, if it is read for the kernel alone.
    /// they go into no term
    /// what was open in the entries' types when the lists were dropped
    /// Where the call's arguments are read.
    /// Which proof is found does not matter: the type, and each that the group declares, is a proposition at sight.
    asked: Vec<TmId>,
    begun: Before,
    call: TmId,
    calls: usize,
    cx: Cx,
    entries: u32,
    entries: Vec<(TmId, u32, u32)>,
    entry: u32,
    fn for_good(&mut self, met: &Met, heard: Heard) -> Finding {
    fn has_looked_in_vain(&self, found: &Finding) -> bool {
    fn holds_text(&self, whole: TmId, part: TmId) -> bool {
    fn is_a_bare_name(&self, t: TmId) -> bool {
    fn is_final(&self, answer: u32) -> bool {
    fn make_final(&mut self, answer: u32) {
    fn tactic<'a>(&self, el: &El<'a, '_>) -> &'a Tactic {
    fn way_down(&self, whole: TmId, part: TmId) -> Vec<TmId> {
    forms: usize,
    given_up: usize,
    goal: Option<Val>,
    heard: Heard,
    in_a_proof: bool,
    lifted: bool,
    lists: usize,
    mark: Mark,
    met: Rc<Met>,
    nested: bool,
    not_read: usize,
    passed: usize,
    pub checked: Vec<TmId>,
    pub dropped: bool,
    pub fn keep_with<T>(&mut self, trial: Trial, found: Res<T>) -> Res<T> {
    pub fn of_an_unmade_call(&self) -> Option<TmId> {
    pub notes: Vec<u32>,
    pub(super) fn check_cap(&mut self, cx: Cx, e: TmId, call: CallId, goal: Goal) -> Res<Out> {
    pub(super) fn in_its_lists(&mut self, met: &Met) -> Cx {
    pub(super) fn lists_around(&self, cx: Cx) -> Option<usize> {
    pub(super) fn no_value_turns_on(&mut self, cx: Cx, ty: Val) -> bool {
    pub(super) fn read_on_demand(&self, met: &Met) -> Vec<TmId> {
    pub(super) fn synth_cap(&mut self, cx: Cx, e: TmId, call: CallId) -> Res<(Out, Val)> {
    read: [usize; 2],
    reading: Option<Mark>,
    shown: Vec<crate::wait::On>,
    tried: bool,
    unsettled: bool,
    watched: Option<usize>,
    whole: bool,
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
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A *row* is a `first_of` with the rows in its list written out. *Lists* are the arguments of a call in a row, the *outer* call, and
//! an *inner* call is written in them.
//! The calls that are rules of the core (s4 §4.13, §4.8): `first_of`, `cap`, and a term that is tried before one in reserve.
/// An inner no that a row has passed, with the terms on which it has.
/// How much there was when a reading of lists began.
/// Lists, each time that they are read.
impl El<'_, '_> {
impl Lists {
mod dropped;
mod inner;
mod reserve;
mod row;
pub struct Lists {
pub struct Passed {
struct Before {
use antt_tree::call::{No, Tactic};
use antt_tree::finding::{Matter, TypeMismatch};
use antt_tree::Finding;
use antt_tree::syntax::{CallId, Tm as Text, TmId};
use antt_values::{Kind, Val};
use crate::wait::{Mark, Trial};
use crate::{Cx, El, Goal, Out, Res};
use std::rc::Rc;
use super::{Arg, Heard, Met, is_a_statement_at_sight};
}
}
}
}
}
