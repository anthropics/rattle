// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A tactic's call (s4 §4.13): what is read when it is met, when it is made, and what becomes of its answer.

mod forms;
mod hand;
mod named;
mod plain;
mod said;
mod sight;

use crate::call::{Applied, End, Head, Leading};
use crate::hover::Noted;
use crate::text::{HOLE, Rule};
use crate::told::{Told, meta};
use crate::unify::{Asked, give_unit};
use crate::wait::{Because, Ending, Ends, Late, Mark, On, Role, Site, Speaks, Until, When};
use crate::{Cx, El, Goal, Named, Out, Res};
use antt_tree::bytes::Bytes;
use antt_tree::call::Remark;
use antt_tree::call::{
    self, Answer, Around, Follows, Form, No, Note, Reads, Said, Shape, Stands, Tactic, Takes, Task,
    Terms,
};
use antt_tree::finding::{
    BlankOrigin, CannotInfer, DependsOnUnadmitted, ExpectedType, Internal, Limit, Matter,
    RewriteUndetermined, Thing, TypeMismatch,
};
use antt_tree::made::{About, Ask, Hovered, Made, NoteKind, OfACall, Shows};
use antt_tree::rows::{self, Kernel};
use antt_tree::syntax::{CallId, DeclId, DeclKind, Marks, Passes, Tm as Text, TmId};
use antt_tree::{Finding, Item, Place};
use antt_values::{
    self as values, BlankId, FIRST_BLANK, Level, Map, Node, Set, Tag, Tm, Val, View, Writer,
};
use hand::{Handed, Holes, Own};
pub use plain::{
    has_one_element_at_sight, holds_data, holds_types, is_a_statement_at_sight, is_plainly_data,
    may_hold_data,
};
use sight::Door;
use std::cell::Cell;
use std::mem::take;
use std::ops::Range;
use std::rc::Rc;

/// What it takes to hand an entry to a task and to load it there.
const AN_ENTRY: u64 = 4;

#[derive(Default)]
pub struct State {
    /// for each entry that was read, the entry in whose text its call stands, and whether it is read as a term
    /// and between which numbers its reading has made levels
    entries: Vec<(u32, bool, u32, u32)>,
    /// entries whose heads had to wait, with the places that they keep
    kept_late: Vec<(u32, TmId, u32)>,
    /// instances that stand for an argument of another kind
    taken_whole: Set<BlankId>,
    /// no blank or level below these numbers is open
    closed: (u32, u32),
    answers: Answers,
    nos: Vec<(No, Option<u32>)>,
    /// nos at a ceiling with which a row has ended after going past them
    ceilings_passed: Vec<u32>,
    /// nos that are not settled, with what was open, and those at which a row or a try has stopped; see `is_final`
    for_now: Map<u32, Option<On>>,
    /// those beside nothing open but what the goal shows, and no variable names
    for_a_goal: Map<u32, Vec<On>>,
    /// of each term that is tried before one in reserve, whether it is kept
    kept: Vec<bool>,
    /// the texts that were checked against what a call had left
    left: Vec<Left>,
    remarks: Vec<(Note, Option<u32>)>,
    /// the tasks whose terms those show
    shown: Vec<(Rc<Met>, Rc<Handed>)>,
    /// the call whose task is being made
    handing: Option<Rc<Met>>,
    /// the call that was handed last stands where a form may name its term
    for_a_form: bool,
    /// the values that were not computed for such a call
    take_long: values::Set<Val>,
    /// a hole stands for a term that was refused
    past_a_no: bool,
    /// the `let`s of a context that hide what is open, until something is solved
    open_lets: (Option<(values::Cx, u32)>, Rc<[(u32, Tm)]>),
    /// the terms of `let`s, by the binders up to each
    lets: Map<Val, values::At>,
    /// over how many levels entries have been bound for the kernel
    asked: u32,
    writer: Writer,
    /// of each clause that is checked, the levels that its check does not have
    clauses: Vec<Vec<u32>>,
    placed: Vec<Vec<(u32, u32)>>,
    calls: Vec<(Option<TmId>, u64)>,
    served: Vec<named::Served>,
    standing: Vec<Standing>,
    /// blanks of entries that have outlived their calls
    obligations: Vec<On>,
    /// blanks that stay open: for want of a call's term, or (`true`) of its goal or of text that was given up
    in_vain: Map<BlankId, bool>,
    rows: Vec<Row>,
    lists: Vec<forms::Lists>,
    /// inner calls that waited to no end
    unmade: Vec<Rc<Met>>,
    /// what is passed over with a note
    not_read: Vec<TmId>,
    /// the nos in lists that rows have gone past
    passed: Vec<forms::Passed>,
}

/// Where text stands among the calls around it.
#[derive(Clone, Copy, Default)]
struct Standing {
    /// the entry of a list that is read; 0: none
    entry: u32,
    /// in a λ of that entry which was read at a type with something open
    open: bool,
    /// in the text of a call, one more than the depth of the outermost; else 0
    outermost: u32,
    /// in a row's lists or in a try; in a try, and in no entry there
    tried: bool,
    reserve: bool,
    /// one more than the innermost try's place in `State::kept`; else 0
    in_a_try: u32,
    /// in text that a task asks for, that goes to the kernel alone, or that is given to what makes a type
    aside: bool,
    /// one more than the innermost lists' place in `State::lists`; 0 outside them, and in a try inside them
    lists: u32,
    /// as `for_a_value` says
    proves: bool,
    /// the clause in whose body it stands, if that is checked; else 0
    clause: u32,
    /// the entries that the matches around have bound out of their order; 0: none
    placed: u32,
}

impl State {
    pub fn mark(&self) -> [usize; 5] {
        let (served, left) = (self.served.len(), self.left.len());
        let (unread, passed) = (self.not_read.len(), self.passed.len());
        [served, left, self.obligations.len(), unread, passed]
    }

    pub fn calls_made(&self) -> usize {
        self.calls.len()
    }

    /// For words: the calls since then were made in a run that is dropped, so they count as no case.
    pub fn are_no_cases(&mut self, since: usize) {
        self.calls[since..].iter_mut().for_each(|it| it.0 = None);
    }

    pub fn back_to(&mut self, [served, left, owed, unread, passed]: [usize; 5]) {
        self.not_read.truncate(unread);
        self.passed.truncate(passed);
        self.obligations.truncate(owed);
        self.left.truncate(left);
        self.served.truncate(served);
    }
}

struct Left {
    text: TmId,
    met: Rc<Met>,
    /// `None`: it has been shown
    ty: Option<Val>,
    notes: Range<u32>,
}

/// A text of the call that has been read.
struct Reading {
    text: TmId,
    tm: Tm,
    ty: Val,
    in_brackets: Vec<bool>,
    /// its number among the entries
    entry: u32,
    /// it is handed over no blanks, and keeps them
    subject: bool,
    /// it has met a blank that was open outside the call
    met_open: Cell<bool>,
    from: Mark,
    to: Mark,
}

impl Reading {
    /// It has made a blank or a level, or left something waiting.
    fn may_be_open(&self) -> bool {
        self.from != self.to
    }
}

enum Is {
    /// each item with the levels and terms that its name is given here
    Name(Vec<(Item, Vec<Level>, Vec<Tm>)>),
    Where(Reading, Option<Reading>),
    Term(Reading),
}

impl Is {
    fn readings(&self) -> impl Iterator<Item = &Reading> {
        let both = match self {
            Is::Name(_) => [None, None],
            Is::Term(it) => [Some(it), None],
            Is::Where(f, it) => [Some(f), it.as_ref()],
        };
        both.into_iter().flatten()
    }

    fn given(&self) -> &[(Item, Vec<Level>, Vec<Tm>)] {
        match self {
            Is::Name(all) => all,
            _ => &[],
        }
    }
}

struct Listed {
    text: TmId,
    whole: TmId,
    back: bool,
    by: Option<TmId>,
    is: Is,
}

enum Arg {
    List(Vec<Listed>),
    Subject(Reading),
    Rest,
}

impl Arg {
    fn readings(&self) -> impl Iterator<Item = &Reading> {
        let (one, all) = match self {
            Arg::Rest => (None, &[][..]),
            Arg::Subject(it) => (Some(it), &[][..]),
            Arg::List(all) => (None, &all[..]),
        };
        (one.into_iter()).chain(all.iter().flat_map(|it| it.is.readings()))
    }
}

/// A call whose text has been read.
struct Met {
    cx: Cx,
    e: TmId,
    call: CallId,
    /// None: it states its type
    goal: Option<Goal>,
    args: Vec<Arg>,
    /// where its reading began and ended, and what was open before
    begun: Mark,
    read: Mark,
    outer: Vec<On>,
    stands: Stands,
    /// the recursive calls that were served in its lists, and how much text had been dropped before it
    served: Range<usize>,
    owed: usize,
    /// of a call in a row: the row's number, and one more than the place of the call's lists
    row: Option<u32>,
    lists: u32,
}

impl Met {
    /// Of a row's call: the place of its lists.
    fn place(&self) -> usize {
        self.lists as usize - 1
    }

    fn listed(&self) -> impl Iterator<Item = &Listed> {
        self.args.iter().flat_map(|it| match it {
            Arg::List(all) => &all[..],
            _ => &[],
        })
    }

    /// The readings of the lists' entries.
    fn entries(&self) -> impl Iterator<Item = &Reading> {
        (self.listed().flat_map(|it| it.is.readings())).filter(|it| !it.subject)
    }

    /// In a row a no is passed over, so each call waits for what may prove a side condition.
    /// Text that is read while a call is made cannot wait.
    fn goes_by_hypotheses(&self, el: &El) -> bool {
        let it = self.tactic(el);
        let reads_then = it.form == Form::OrElse || it.reads == Reads::OnDemand;
        self.row.is_some() || it.by_hypotheses || reads_then
    }

    /// A call in its text goes by what is around, so it waits for that too.
    fn holds_a_call(&self, el: &El) -> bool {
        let call = |t| matches!(el.tree[t], Text::Call(_));
        let mut read = self.args.iter().flat_map(Arg::readings);
        read.any(|it| it.may_be_open() && el.find_text(it.text, call).is_some())
    }

    /// Its goal, or the type of its subject.
    fn about(&self) -> Option<Val> {
        let subject = self.args.iter().find_map(|it| match it {
            Arg::Subject(it) => Some(it.ty),
            _ => None,
        });
        self.goal.map(|it| it.ty).or(subject)
    }

    fn is_closed(&self) -> bool {
        self.entries().all(|it| !it.may_be_open())
    }

    fn tactic<'a>(&self, el: &El<'a, '_>) -> &'a Tactic {
        el.tactic_of(self.call).expect("it was met")
    }

    fn shape<'a>(&self, el: &El<'a, '_>) -> &'a Shape {
        &self.tactic(el).shapes[el.tree[self.call].shape as usize]
    }
}

fn sight_of(met: &Rc<Met>) -> crate::wait::Sees {
    let met = met.clone();
    Rc::new(move |el| (el.sees(&met), !el.cannot_work_on_its_text(&met)))
}

/// The result of a task.
enum Came {
    Term(Out, Val),
    No(Heard),
    /// for want of its goal or of an inner call's term
    Unmade,
}

/// What is taken of an answer.
#[derive(Clone, Copy, PartialEq)]
enum Wanted {
    All,
    No,
    /// a no, with its words
    Words,
}

/// A tactic's no.
#[derive(Clone)]
struct Heard {
    /// at the call's last word
    at_last: bool,
    /// as [`No::says_little`], [`No::goal_fails`] and [`No::broke_off`]
    rank: u8,
    goal_fails: bool,
    broke_off: bool,
    /// the tactic gave no answer at all
    declined: bool,
    /// what it names as open from outside
    open: Option<On>,
    /// its number, and its remarks
    answer: u32,
    notes: Range<u32>,
}

/// The answers to a group's tasks, by a hash of the call and the task. A second run takes them, but for tasks that asked something while
/// they ran. It makes a task again for words alone ([`Answer::with_the_words_of`]).
#[derive(Default)]
pub struct Answers {
    known: Map<[u64; 2], Answer>,
    /// For the run that seeks words: the no of a task that asked for look-ups alone, if it said no each time.
    said_no: Map<[u64; 2], Option<Answer>>,
    /// how many rows have begun
    rows: u32,
    /// where the rule for cases has met its bound
    at_the_bound: Set<Tm>,
    /// what the kernel has said of long comparisons
    judged: Map<Vec<u8>, antt_tree::made::Answer>,
}

impl Answers {
    /// Keeps each answer under its key, whose last bit says whether the run had turned. It is kept for the other reading too, unless a
    /// tactic asked what follows and could answer otherwise there. For a row the last answer decides.
    fn keep(&mut self, all: Vec<([u64; 2], Answer)>, told: bool) {
        let both =
            |it: &([u64; 2], Answer)| matches!(it.1.said, Said::Term(_)) == (it.0[1] & 1 == 1);
        if !told || all.last().is_some_and(both) {
            (self.known).extend(all.iter().map(|([a, b], it)| ([*a, b ^ 1], it.clone())));
        }
        self.known.extend(all);
    }
}

/// The tasks of a row so far, and their answers, as long as each can be kept.
struct Row {
    number: u32,
    answers: Option<Vec<([u64; 2], Answer)>>,
    /// so many of them are not to the call in hand
    earlier: usize,
    told: bool,
    tasks: Vec<(Rc<Met>, Task, Rc<Handed>)>,
}

impl<'a> El<'a, '_> {
    fn tactic_of(&self, call: CallId) -> Option<&'a Tactic> {
        self.tactics.tactic(self.tree[call].tactic)
    }

    /// `cap` is a form of the language, which chooses nothing.
    pub fn calls_a_tactic(&self, t: TmId) -> bool {
        matches!(self.tree[t], Text::Call(call) if self.tactic_of(call).is_none_or(|it| it.form != Form::Cap))
    }

    fn met(&mut self, e: TmId, call: CallId) -> Res<(&'a Tactic, &'a Shape)> {
        match self.tactic_of(call) {
            Some(it) => {
                // (`cap`, `first_of` and `or_else` use no set of rules, so the call's own is passed over)
                let set =
                    |&own: &TmId| matches!(self.tree[own], Text::Brought(..) | Text::Global(..));
                let own = self.tree[call].own.filter(set);
                (own.filter(|_| it.form != Form::Task))
                    .inspect(|&it| self.pass_over(it, Rule::Name));
                Ok((it, &it.shapes[self.tree[call].shape as usize]))
            }
            None => Err(Finding::internal(
                self.tree.at(e),
                "antt has no code for this tactic",
            )),
        }
    }
}

impl El<'_, '_> {
    pub fn check_call(&mut self, cx: Cx, e: TmId, call: CallId, goal: Goal) -> Res<Out> {
        let (tactic, shape) = self.met(e, call)?;
        if let Some((out, ty)) = self.as_first_read(cx, e)? {
            return self.meet(cx, e, out, ty, goal);
        }
        let out = match tactic.form {
            Form::Cap => self.check_cap(cx, e, call, goal),
            Form::FirstOf => self.first_of(cx, e, goal, None),
            Form::OrElse => {
                let met = Rc::new(self.begin_call(cx, e, call, Some(goal))?.0);
                self.when_it_can(met, goal.ty, move |el, met, _| {
                    // (which term serves would decide the goal)
                    match el.call_waits_for(met).filter(|_| !el.sketch) {
                        Some(open) if el.goal_is_open(met) => {
                            Err(el.waits_in_the_end(cx, (e, call), Some(goal), open))
                        }
                        _ => el.or_else(cx, e, call, goal),
                    }
                })
            }
            Form::Task => {
                let its = (!shape.states).then_some(goal);
                self.once_it_may_be_read(cx, (e, call), its, goal.ty, move |el| {
                    let met = el.read_call(cx, e, call, its)?;
                    el.made_at(Rc::new(met), goal)
                })
            }
        }?;
        self.was_read(cx, e, out)?;
        let chooses = tactic.form != Form::Task || shape.takes.iter().all(|&it| it == Takes::List);
        self.note_a_choice(cx, e, goal.ty, chooses);
        self.note_a_call(cx, e, out.tm, goal.ty);
        self.became_at_a_leaf(cx, e, out.tm, goal.ty);
        Ok(out)
    }

    pub fn synth_call(&mut self, cx: Cx, e: TmId, call: CallId) -> Res<(Out, Val)> {
        if let Some(taken) = self.as_first_read(cx, e)? {
            return Ok(taken);
        }
        let (out, ty) = self.stated_by_a_call(cx, e, call)?;
        self.was_read(cx, e, out)?;
        self.note_a_choice(cx, e, ty, false);
        self.note_a_call(cx, e, out.tm, ty);
        self.became_at_a_leaf(cx, e, out.tm, ty);
        Ok((out, ty))
    }

    fn stated_by_a_call(&mut self, cx: Cx, e: TmId, call: CallId) -> Res<(Out, Val)> {
        let (tactic, shape) = self.met(e, call)?;
        if !shape.states {
            return Err(self.has_no_goal(e, call, tactic));
        }
        if tactic.form == Form::Cap {
            return self.synth_cap(cx, e, call);
        }
        if self.holds_up_its_text(cx, call, None).is_some() {
            let ty = self.type_of_a_call(cx, e, call);
            return Ok((self.check_call(cx, e, call, Goal::part(ty))?, ty));
        }
        let met = Rc::new(self.read_call(cx, e, call, None)?);
        if self.waits(&met)?.is_none() {
            return match self.make(&met, When::Ready)? {
                Came::Term(out, ty) => Ok((out, ty)),
                came => {
                    if let Came::No(no) = came {
                        self.past_or_refused(cx, &met, no)?;
                    }
                    let ty = self.type_of_a_call(cx, e, call);
                    if let View::Blank(b, _) = self.m.view(ty) {
                        self.tasks.in_vain.insert(b, false);
                    }
                    Ok((self.not_made(&met, ty, true)?, ty))
                }
            };
        }
        let ty = self.type_of_a_call(cx, e, call);
        Ok((self.made_at(met, Goal::part(ty))?, ty))
    }

    /// Such a call decides nothing in its goal.
    pub fn is_a_call_with_lists_alone(&self, t: TmId) -> bool {
        let Text::Call(call) = self.tree[t] else {
            return false;
        };
        let shape = self.tree[call].shape as usize;
        let lists = |it: &Tactic| it.shapes[shape].takes.iter().all(|&it| it == Takes::List);
        self.tactic_of(call).is_some_and(lists)
    }

    fn type_of_a_call(&mut self, cx: Cx, e: TmId, call: CallId) -> Val {
        let tactic = Thing::Item(self.tree[call].tactic);
        let what = BlankOrigin::Called { tactic };
        (self.type_blank(cx, self.tree.at(e), what, Role::Free))
            .1
            .val
    }

    fn has_no_goal(&self, e: TmId, call: CallId, row: &Tactic) -> Finding {
        let (it, took) = (self.tree[call], self.tree[call].args.len());
        let plain = row.shapes.iter().filter(|it| !it.only && !it.states);
        let lengths = || plain.clone().map(|it| it.takes.len());
        let more = lengths().any(|n| n > took);
        match () {
            _ if more && !it.options.is_empty() => CannotInfer::TacticCallEndedByAnOptionHasNoGoal,
            _ if took == 0 => CannotInfer::TacticWithNoArgumentHasNoGoal,
            _ if lengths().any(|n| n < took) => CannotInfer::TacticThatCouldTakeFewerHasNoGoal,
            _ if more => CannotInfer::TacticThatCouldTakeMoreHasNoGoal,
            _ => CannotInfer::TacticAtItsFullArityHasNoGoal,
        }
        .at(self.tree.at(e))
    }

    fn standing(&self, cx: Cx) -> Standing {
        let at = self.ambient(cx).calls.checked_sub(1);
        at.map_or_else(Standing::default, |k| self.tasks.standing[k as usize])
    }

    fn with_standing(&mut self, cx: Cx, change: impl FnOnce(&mut Standing)) -> Cx {
        let mut it = self.standing(cx);
        change(&mut it);
        self.tasks.standing.push(it);
        let at = self.tasks.standing.len() as u32;
        self.with_ambient(cx, |it| it.calls = at)
    }

    /// The context for a λ that is read at this type.
    pub fn for_a_lambda(&mut self, cx: Cx, ty: Val) -> Cx {
        let here = self.standing(cx);
        match here.entry > 0 && !here.open && self.first_open(ty).is_some() {
            true => self.with_standing(cx, |it| it.open = true),
            false => cx,
        }
    }

    /// The context for the arguments of a call. Those of a head that is written to give a type stand in a type.
    pub fn for_arguments(&mut self, cx: Cx, e: TmId, head: Head) -> Cx {
        let mut ty = match head {
            _ if !self.has_a_hole(e) => return cx,
            Head::Const(_, ty, ..) => ty,
            Head::Term(_, ty) if ty.tag() == Tag::Pi => self.m.text_in(ty),
            Head::Term(..) => return cx,
        };
        while let Node::Pi(_, cod) = self.m.node(ty) {
            ty = cod;
        }
        match self.m.node(ty) {
            Node::Type(_) => self.with_standing(cx, |it| it.aside = true),
            _ => cx,
        }
    }

    fn body_has_a_hole(&self, d: DeclId) -> bool {
        self.m.meter.probe();
        let whole = |&d: &DeclId| match self.tree[d].kind {
            DeclKind::Function { ty, .. } if self.has_a_hole(ty) => true,
            _ => self.body_has_a_hole(d),
        };
        match self.tree[d].kind {
            DeclKind::Function { clauses, .. } => self.tree[clauses]
                .iter()
                .any(|it| self.has_a_hole(it.body) || self.tree[it.wheres].iter().any(whole)),
            DeclKind::Open { value, .. } => self.has_a_hole(value),
            _ => true,
        }
    }

    fn stands(&self, cx: Cx) -> Stands {
        let (here, root) = (self.ambient(cx), self.tree[self.tree.root()]);
        let line = matches!(root.kind, DeclKind::Open { .. });
        let body = !line && (here.in_where || !here.declared_type);
        Stands {
            signature: !body,
            abbrev: body && !root.sealing.opaque,
            unfoldable: body && root.sealing.unfoldable,
            named: here.in_a_value,
            in_a_type: here.declared_type || self.is_in_a_type(cx),
            tried: self.standing(cx).reserve,
            in_a_try: self.standing(cx).tried,
            seeks: self.wording,
            ..Stands::default()
        }
    }

    /// Other declarations read a term that is made here.
    fn others_read(&self, cx: Cx, call: CallId) -> bool {
        let here = self.ambient(cx);
        let holes = || match self.tree[here.decl].kind {
            _ if !self.sketch => false,
            DeclKind::Function { ty, .. } if here.declared_type && !here.in_where => {
                let blocks = self.tree[self.tree.blocks].iter();
                let params = blocks.flat_map(|it| &self.tree[it.params]);
                (params.map(|it| it.ty).chain([ty])).any(|t| self.has_a_hole(t))
            }
            _ => self.body_has_a_hole(here.decl),
        };
        let chooses = self.tactic_of(call).is_some_and(|it| !it.chooses_nothing);
        !self.is_in_a_shut_body(cx) && chooses && !holes()
    }

    pub fn is_in_a_shut_body(&self, cx: Cx) -> bool {
        let stands = self.stands(cx);
        !(stands.abbrev || stands.unfoldable || stands.signature)
    }

    fn listed(&self, list: TmId) -> Vec<(TmId, Option<TmId>)> {
        let one = [list];
        let all = match self.tree[list] {
            Text::Tuple(parts) => &self.tree[parts],
            _ => &one[..],
        };
        let each = |&t: &TmId| match self.tree[t] {
            Text::Brought(set, members) => {
                Vec::from_iter(self.tree[members].iter().map(|&it| (it, Some(set))))
            }
            _ => vec![(t, None)],
        };
        all.iter().flat_map(each).collect()
    }

    /// The term, its type, and which of the arguments that it still takes are in `⦃ ⦄`. With no way of reading: a `where` function by
    /// itself.
    fn synth_entry(&mut self, cx: Cx, e: TmId, reads: Option<Reads>) -> Res<(Tm, Val, Vec<bool>)> {
        let (at, mut skeleton) = (self.tree.at(e), 0);
        let (out, ty) = match (self.tree[e], self.tree[self.head_and_args(e).0], reads) {
            (Text::Where(g), _, None) => {
                let (out, ty);
                (out, ty, skeleton) = self.where_head(cx, g, at)?;
                (out, ty)
            }
            (
                _,
                head @ (Text::Var(_)
                | Text::Proj(..)
                | Text::ProjN(..)
                | Text::Global(..)
                | Text::FromOutside(_)
                | Text::Con(_)
                | Text::Where(_)
                | Text::Sibling(_)
                | Text::Derived { .. }),
                _,
            ) => {
                let keeps = reads == Some(Reads::OfTheRest) && !matches!(head, Text::Sibling(_));
                let end = if keeps { End::Keep } else { End::Synth };
                let found = self.guarded_synth(cx, at, |el| {
                    let it = el.whole_call(cx, e, end, false)?;
                    let it = if keeps {
                        el.past_what_is_given(cx, at, it)?
                    } else {
                        it
                    };
                    skeleton = it.skeleton;
                    Ok((it.out, it.ty))
                })?;
                let how = antt_tree::made::Shows::Synthesized;
                self.hover_node(cx, e, how, found.0.tm, found.1);
                found
            }
            _ => self.part_by_part(|el| el.synth(cx, e, false))?,
        };
        Ok((out.tm, ty, self.in_brackets(skeleton)))
    }

    fn in_brackets(&self, skeleton: u32) -> Vec<bool> {
        let all = self.places(skeleton);
        all.map(|it| it.is_some_and(|it| it.instance)).collect()
    }

    /// The head of the entry `e` had to wait, and keeps these places.
    pub fn note_kept_late(&mut self, cx: Cx, e: TmId, skeleton: u32) {
        (self.tasks.kept_late).push((self.standing(cx).entry, e, skeleton));
    }

    /// Of the places that an entry keeps, the first are filled if they take a proof or the one element of a type.
    pub fn past_what_is_given(&mut self, cx: Cx, at: Place, mut it: Applied) -> Res<Applied> {
        while it.skeleton != 0 {
            let (pi, (implicit, rest)) = (self.m.former(it.ty), self.place(it.skeleton));
            if self.m.kind_of(pi) != Some(values::Kind::Pi) {
                break;
            }
            if let Some(phi) = self.partial(pi) {
                if !self.behind_proofs(self.m.text_in(pi), it.skeleton) {
                    break;
                }
                (it.out, it.ty) = self.at_its_proof(cx, at, it.out, pi, phi)?;
            } else {
                let dom = self.m.pi_dom(pi);
                let Some(x) = implicit.and_then(|_| self.m.only_element(cx.depth(), dom)) else {
                    break;
                };
                let value = self.later(cx, x);
                it.out = Out::term(self.m.out().app(it.out.tm, &[x]));
                it.ty = self.m.pi_cod(pi, value);
            }
            it.skeleton = rest;
        }
        Ok(it)
    }

    /// What the blocks around and the `use` lines pass to the items of a bare name.
    fn given_here(&mut self, cx: Cx, e: TmId) -> Res<Vec<(Item, Vec<Level>, Vec<Tm>)>> {
        let (at, blocks) = (self.tree.at(e), &self.looks.around().blocks);
        let (items, passes) = match self.tree[e] {
            Text::Global(g, passes) if !(blocks.is_empty() && passes.steps.is_empty()) => {
                (vec![g], passes)
            }
            Text::Con(all) if !(blocks.is_empty() || self.is_apart_from_its_blocks(e)) => {
                (self.tree[all].to_vec(), Passes::default())
            }
            _ => return Ok(Vec::new()),
        };
        let mut all = Vec::new();
        for g in items {
            let of = match self.looks.row(g).kind {
                rows::Kind::Con { sort } => sort,
                _ => g,
            };
            let shared = self.looks.row(of).shared_with(blocks).unwrap_or_default();
            let it = self.passed_silently(cx, of, shared, Some(passes), at)?;
            let shared = (0..it.shared.0).map(|p| self.m.level_param(p));
            let levels = shared.chain(it.levels).collect();
            let args = match it.leading {
                Leading::Passed(terms) => self.m.parts(terms).to_vec(),
                _ => self.block_parameters_for(cx, of, it.shared.1, at)?,
            };
            let args = args.into_iter().map(|v| self.quote(cx, v)).collect();
            all.push((g, levels, args));
        }
        Ok(all)
    }

    /// Where the text of a new entry stands, and its number.
    fn a_new_entry(&mut self, cx: Cx, applied: bool) -> (Cx, u32) {
        let cx = self.inside_a_call(cx);
        let (around, levels) = (self.standing(cx).entry, self.mark().levels);
        (self.tasks.entries).push((around, applied, levels, u32::MAX));
        let number = self.tasks.entries.len() as u32;
        let cx = self.with_standing(cx, |it| {
            (it.entry, it.open, it.reserve) = (number, false, false)
        });
        (cx, number)
    }

    fn reading(&mut self, cx: Cx, text: TmId, reads: Option<Reads>, entry: bool) -> Res<Reading> {
        let applied = entry && reads == Some(Reads::Applied);
        let (from, (cx, number)) = (self.mark(), self.a_new_entry(cx, applied));
        let outer = self.told.in_hand.replace(text);
        let found = self.synth_entry(cx, text, reads);
        self.told.in_hand = outer;
        self.tasks.entries[number as usize - 1].3 = self.mark().levels;
        // (the members of a set share its place)
        let member = self.tree.marks(text).has(Marks::BROUGHT).then_some(text);
        let (tm, ty, in_brackets) = found.map_err(|no| no.in_text(member))?;
        self.mark_read(text);
        match (self.m.open(ty), self.m.terms.var(tm), self.tree.at(text)) {
            _ if matches!(self.tree[text], Text::Hole { .. }) => {}
            (Val::INTERVAL, None, at) => return Err(CannotInfer::DimensionWhereATermIsRead.at(at)),
            (Val::COF_SORT, None, at) => return Err(ExpectedType::CofibrationAsATerm.at(at)),
            _ => {}
        }
        Ok(Reading {
            text,
            tm,
            ty,
            in_brackets,
            entry: number,
            subject: !entry,
            met_open: Cell::default(),
            from,
            to: self.mark(),
        })
    }

    /// The blank is an entry's, and a match may read a level off its type.
    pub fn shows_a_level(&mut self, b: BlankId) -> Option<On> {
        let entry = self.standing(self.origin(b).cx).entry.checked_sub(1)?;
        let open = self.first_open(self.m.row(b).ty);
        open.filter(|on| self.tasks.entries[entry as usize].1 && matches!(on, On::Level(_)))
    }

    /// A look-up in an entry waits no longer if types have decided its argument, or if it stands under an instance of the entry's own.
    /// `after`: the task has been made; a tactic that may match the argument goes first.
    fn look_ups_end(&mut self, met: &Met, after: bool) -> Res {
        let matches = met.tactic(self).reads == Reads::Applied;
        if self.nothing_waits() || matches != after {
            return Ok(());
        }
        for it in met.entries().filter(|it| it.may_be_open()) {
            for b in (it.from.blanks..self.mark().blanks).map(BlankId) {
                let (origin, here) = (self.origin(b), self.ambient(met.cx).instances);
                let own = !matches && self.ambient(origin.cx).instances != here;
                let ends = origin.role == Role::Instance && (own || !self.is_open(b));
                if ends && self.made_in(it.entry, b) {
                    self.its_last_word(b, Ending::Text)?;
                }
            }
        }
        Ok(())
    }

    /// A comparison in the call's text has solved the instance, or another blank by it alone.
    fn types_decide(&mut self, met: &Met, b: BlankId) -> bool {
        let is_it = |el: &mut Self, other| {
            let v =
                el.m.solution(other)
                    .filter(|_| el.role(other) == Role::Free);
            let v = v.map(|v| el.m.open(v));
            v.is_some_and(|v| matches!(el.m.view(v), View::Blank(it, _) if it == b))
        };
        let mut others = (met.begun.blanks..self.mark().blanks).map(BlankId);
        self.m.meter.walk(others.len() as u64);
        !self.is_open(b)
            || self.tasks.taken_whole.contains(&b)
            || b.0 >= met.begun.blanks && others.any(|it| is_it(self, it))
    }

    /// Notes for `types_decide` an argument that a call's types have given, for which no blank was made.
    pub fn types_give(&mut self, v: Val) {
        if let (true, View::Blank(b, _)) = (v.stale(), self.m.view(v))
            && self.role(b) == Role::Instance
        {
            self.tasks.taken_whole.insert(b);
        }
    }

    pub(super) fn ends_in_a_path(&mut self, cx: Cx, ty: Val) -> bool {
        let end = self.under_its_arguments(cx, ty);
        matches!(self.m.view(end), View::Ext(1, ..))
    }

    pub(super) fn under_its_arguments(&mut self, cx: Cx, mut ty: Val) -> Val {
        let mut k = cx.k;
        loop {
            ty = self.m.former(ty);
            let View::Pi(..) = self.m.view(ty) else {
                return ty;
            };
            let (dom, x);
            dom = self.m.pi_dom(ty);
            (k, x) = self.m.assume(k, dom);
            ty = self.m.pi_cod(ty, x);
        }
    }

    /// What is open outside, for which the end of an entry's type waits: whether the entry is an equation is not known.
    fn an_entry_of_no_known_form(&mut self, met: &Met) -> Option<On> {
        let named = self.named_outside(met);
        met.entries().find_map(|it| {
            let end = self.under_its_arguments(met.cx, it.ty);
            let on = On::Blank(self.m.blocker(end)?);
            let from = self.comes_from_outside(it, &named, on)?;
            self.is_older(met.begun, from).then_some(from)
        })
    }

    /// `made`: none if the call is not made, and no name is read.
    fn entry(
        &mut self,
        cx: Cx,
        (whole, by): (TmId, Option<TmId>),
        (reads, made): (Reads, Option<&Tactic>),
        alone: bool,
    ) -> Res<Listed> {
        let constructors = made.map(|it| it.takes_constructors);
        let lists = self.lists_around(cx);
        let (text, back) = match self.tree[whole] {
            Text::Back(text) => (text, true),
            _ => (whole, false),
        };
        if let (Text::Con(all), Some(true)) = (self.tree[text], constructors)
            && reads != Reads::OnDemand
        {
            let unadmitted = |&g: &Item| self.looks.row(g).kernel == Kernel::Unadmitted;
            if self.tree[all].iter().all(unadmitted) {
                let call = self.tree.at(text);
                let it = DependsOnUnadmitted::DataTypeOfAConstructorNotAdmitted { call };
                return Err(it.at(call));
            }
        }
        let a_name = match self.tree[text] {
            _ if reads == Reads::OnDemand && constructors.is_some() => true,
            _ if lists.is_some_and(|k| self.tasks.lists[k].checked.contains(&text)) => true,
            Text::Global(g, _) if constructors.is_some() => match self.looks.row(g).kernel {
                Kernel::Def(_) | Kernel::Sealed(_) => true,
                Kernel::Field(_) => false,
                _ => by.is_some(),
            },
            Text::Global(..) => true,
            Text::FromOutside(_) => constructors.is_none(),
            // (a square is no lemma)
            Text::Con(all) if constructors == Some(true) => self.tree[all].iter().any(|&g| {
                let Kernel::Con(c) = self.looks.row(g).kernel else {
                    return true;
                };
                let c = self.m.con_id(c.data, c.con);
                self.m.con_of(c).2.dims < 2
            }),
            Text::Con(_) => constructors.is_none(),
            _ => false,
        };
        if back {
            self.mark_read(whole);
        }
        if let (true, Text::Global(..) | Text::FromOutside(_) | Text::Con(_)) =
            (a_name, self.tree[text])
        {
            self.pass_over(text, Rule::Name);
        }
        let is = match self.tree[text] {
            _ if a_name && constructors.is_none() => Is::Name(Vec::new()),
            _ if a_name => Is::Name(self.given_here(cx, text)?),
            Text::Where(_) => {
                let f = self.reading(cx, text, None, true)?;
                // (`rw` may be meant to open its calls, if it stands among others with no mark)
                let a_term = made.is_some_and(|it| {
                    reads == Reads::Applied && (it.by_hypotheses || !it.matches)
                        || it.matches && (alone || back || self.ends_in_a_path(cx, f.ty))
                });
                let trial = self.begin_trial();
                match self.reading(cx, text, Some(reads), true) {
                    Err(no) if !(no.is_declined() || a_term) => {
                        self.drop_trial(trial).does_not_count(Because::ItsNoAlone);
                        self.passes_over(&no);
                        Is::Where(f, None)
                    }
                    term => Is::Where(f, Some(self.keep_with(trial, term)?)),
                }
            }
            _ => Is::Term(self.reading(cx, text, Some(reads), true)?),
        };
        Ok(Listed {
            text,
            whole,
            back,
            by,
            is,
        })
    }

    /// The call with its subject read, and its lists, whose entries are yet to be read.
    fn begin_call(
        &mut self,
        cx: Cx,
        e: TmId,
        call: CallId,
        goal: Option<Goal>,
    ) -> Res<(Met, Vec<(usize, TmId)>)> {
        let (it, shape) = (self.tree[call], self.met(e, call)?.1);
        let (mut args, mut lists, served) = (Vec::new(), Vec::new(), self.tasks.served.len());
        let (begun, outer, owed) = (self.mark(), self.open_now(), self.owed().len());
        let own = it.own.map(|own| (own, Takes::List));
        let all = self.tree[it.args]
            .iter()
            .copied()
            .zip(shape.takes.iter().copied());
        for (text, takes) in all.chain(own) {
            lists.extend((takes == Takes::List).then_some((args.len(), text)));
            args.push(match takes {
                Takes::List => Arg::List(Vec::new()),
                Takes::Rest => Arg::Rest,
                Takes::Subject => {
                    Arg::Subject(self.reading(cx, text, Some(Reads::Applied), false)?)
                }
            });
        }
        let met = Met {
            cx,
            e,
            call,
            goal,
            args,
            begun,
            read: self.mark(),
            outer,
            stands: Stands {
                probe: (self.mode.probe)
                    .filter(|(at, _)| at.start <= it.name_at.start && it.name_at.end <= at.end)
                    .map(|it| it.1),
                ..self.stands(cx)
            },
            served: served..self.tasks.served.len(),
            owed,
            row: None,
            lists: 0,
        };
        Ok((met, lists))
    }

    /// The text of a call, read once, when the call is met (s4 §4.13).
    fn read_call(&mut self, cx: Cx, e: TmId, call: CallId, goal: Option<Goal>) -> Res<Met> {
        let (mut met, lists) = self.begin_call(cx, e, call, goal)?;
        let it = met.tactic(self);
        let reads = (it.reads, Some(it));
        self.read_lists(cx, &mut met, lists, reads).map(|()| met)
    }

    /// The tuple of a list and the sets in it are no terms.
    pub(super) fn takes_apart(&mut self, list: TmId) {
        let (tree, one) = (self.tree, [list]);
        let all = match tree[list] {
            Text::Tuple(parts) => {
                self.mark_read(list);
                &tree[parts]
            }
            _ => &one[..],
        };
        for &it in all {
            if let Text::Brought(set, _) = tree[it] {
                self.mark_read(it);
                self.pass_over(set, Rule::Name);
            }
        }
    }

    fn read_lists(
        &mut self,
        cx: Cx,
        met: &mut Met,
        lists: Vec<(usize, TmId)>,
        reads: (Reads, Option<&Tactic>),
    ) -> Res {
        for (k, list) in lists {
            self.takes_apart(list);
            let all = self.listed(list).into_iter();
            let alone = all.len() == 1;
            let all = all.map(|entry| match met.lists {
                0 => self.entry(cx, entry, reads, alone),
                _ => self.entry_of_a_row(met, entry.0, |el| el.entry(cx, entry, reads, alone)),
            });
            let mut all = all.collect::<Res<Vec<_>>>()?;
            for it in &mut all {
                if let Is::Term(it) = &mut it.is {
                    it.subject = met.tactic(self).goes_by_types() && self.has_a_hole(it.text);
                }
            }
            met.args[k] = Arg::List(all);
        }
        (met.read, met.served.end) = (self.mark(), self.tasks.served.len());
        if !met.outer.is_empty() {
            let named = self.named_outside(met);
            for it in met.entries().filter(|it| it.may_be_open()) {
                (it.met_open).set(self.meets_what_is_open(it, &named));
            }
        }
        Ok(())
    }

    /// What the comparisons in its text force is solved.
    fn lists_end(&mut self, met: &Met) -> Res {
        match self.nothing_open() || met.read == met.begun {
            true => Ok(()),
            false => self.horizon_between([met.begun, met.read, self.mark()], Ends::ItsOwn),
        }
    }

    fn waits(&mut self, met: &Met) -> Res<Option<On>> {
        self.lists_end(met)?;
        let (whole, refused) = (self.tree.at(met.e), self.told.refused_at);
        let refused = refused.is_some_and(|it| whole.start <= it.start && it.end <= whole.end);
        while refused && self.guess()? {
            self.lists_end(met)?;
        }
        let mut found = self.call_waits_for(met);
        while let Some(On::Blank(b)) = found {
            give_unit(self, b);
            if self.is_open(b) {
                break;
            }
            self.settle()?;
            found = self.call_waits_for(met);
        }
        Ok(found)
    }

    /// Where others read the term, the call's text decides nothing around it: it is read when all that is known.
    pub(super) fn once_it_may_be_read(
        &mut self,
        cx: Cx,
        (e, call): (TmId, CallId),
        goal: Option<Goal>,
        ty: Val,
        go: impl FnOnce(&mut El<'_, '_>) -> Res<Out> + 'static,
    ) -> Res<Out> {
        if self.holds_up_its_text(cx, call, goal).is_none() {
            return go(self);
        }
        let until = Until::Asked(Box::new(move |el| el.holds_up_its_text(cx, call, goal)));
        let at = self.tree.at(e);
        self.wait(cx, ty, at, until, Speaks::Refuses, move |el, when| {
            let last = when == When::Last && el.ending() != Ending::Dropped;
            while let Some(open) = last.then(|| el.holds_up_its_text(cx, call, goal)).flatten() {
                if let On::Blank(b) = open {
                    el.its_one_element(b);
                }
                if el.still_open(open) {
                    return Err(el.waits_in_the_end(cx, (e, call), goal, open));
                }
                el.settle()?;
            }
            go(el)
        })
    }

    pub(super) fn waits_in_the_end(
        &mut self,
        cx: Cx,
        (e, call): (TmId, CallId),
        goal: Option<Goal>,
        open: On,
    ) -> Finding {
        let (tactic, open) = (Thing::Item(self.tree[call].tactic), meta(open));
        let goal = self.show(cx, goal.map_or(Val::INTERVAL, |it| it.ty));
        let no = match self.others_read(cx, call) {
            true => RewriteUndetermined::WaitsWhereItsTermIsRead { tactic, open, goal },
            false => RewriteUndetermined::WaitsForWhatItGoesBy { tactic, open, goal },
        };
        no.at(self.tree.at(e)).about(open)
    }

    /// `go` is run when the call waits for nothing, or for its last word.
    fn when_it_can(
        &mut self,
        met: Rc<Met>,
        ty: Val,
        go: impl FnOnce(&mut El<'_, '_>, &Rc<Met>, When) -> Res<Out> + 'static,
    ) -> Res<Out> {
        self.waiting(met, ty, false, go)
    }

    /// `for_a_match`: the call stands in an entry, and says nothing before the match of that.
    fn waiting(
        &mut self,
        met: Rc<Met>,
        ty: Val,
        for_a_match: bool,
        go: impl FnOnce(&mut El<'_, '_>, &Rc<Met>, When) -> Res<Out> + 'static,
    ) -> Res<Out> {
        self.m.meter.probe();
        match self.waits(&met)? {
            Some(first) => self.waits_to_be_made(met, ty, (first, for_a_match), go),
            None => go(self, &met, When::Ready),
        }
    }

    fn waits_to_be_made(
        &mut self,
        met: Rc<Met>,
        ty: Val,
        (first, for_a_match): (On, bool),
        go: impl FnOnce(&mut El<'_, '_>, &Rc<Met>, When) -> Res<Out> + 'static,
    ) -> Res<Out> {
        let (it, read, tactic) = (
            met.clone(),
            self.others_read(met.cx, met.call),
            met.tactic(self),
        );
        // (at an open goal these have nothing to say but no)
        let lists_alone = met.shape(self).takes.iter().all(|&it| it == Takes::List);
        let for_its_goal = (tactic.asks_for_its_goal || lists_alone) && self.goal_is_open(&met);
        let nearly = self.lacks_side_conditions_alone(&met);
        let stuck = self.cannot_work_on_its_text(&met);
        let late = self.has_an_open_equation(&met);
        // (its last term may tell what the match of the call around seeks)
        let decides = nearly && met.args.iter().any(|it| matches!(it, Arg::Rest));
        let until = Until::Asked(Box::new(move |el| match el.still_open(first) {
            true => Some(first),
            false if for_its_goal && !el.goal_is_open(&it) => None,
            false if !nearly && el.lacks_side_conditions_alone(&it) => None,
            false if stuck && !el.cannot_work_on_its_text(&it) => None,
            false if late && !el.has_an_open_equation(&it) => None,
            false => el.call_waits_for(&it),
        }));
        // (while it waits it can only be refused, so it lets all others speak)
        let barred = tactic.by_hypotheses && self.passes_over_nothing(&met);
        // (a call that cannot take an entry as it is refuses)
        let hindered = |it| matches!(self.hinders_binding(&met, it, false), Some((_, false)));
        let speaks = match () {
            _ if read || for_its_goal || for_a_match || barred => Speaks::Refuses,
            _ if stuck || !tactic.matches && met.entries().any(hindered) => Speaks::AfterItsText,
            _ if met.goes_by_hypotheses(self) => Speaks::ByWhatIsKnown,
            _ if late => Speaks::ByAnOpenEquation,
            _ => Speaks::ByItsMatch,
        };
        let (at, until) = (self.tree.at(met.e), (until, Some(sight_of(&met))));
        self.wait_seeing(met.cx, ty, at, until, speaks, move |el, when| {
            let why = el.ending();
            el.before_the_woken([met.begun, met.read], |el| match when {
                When::Ready => el.when_it_can(met, ty, go),
                When::Last if why == Ending::Matching && !decides => el.waiting(met, ty, true, go),
                When::Last => {
                    el.lists_end(&met)?;
                    el.last_word(&met, (ty, why), go)
                }
            })
        })
    }

    /// A call that still waits at the end of its text is made there.
    fn last_word(
        &mut self,
        met: &Rc<Met>,
        (ty, why): (Val, Ending),
        go: impl FnOnce(&mut El<'_, '_>, &Rc<Met>, When) -> Res<Out>,
    ) -> Res<Out> {
        let (read, open_goal) = (self.others_read(met.cx, met.call), self.goal_is_open(met));
        let lists_alone = met.shape(self).takes.iter().all(|&it| it == Takes::List);
        let in_its_words = open_goal && met.tactic(self).asks_for_its_goal;
        // (a case is compiled whole, so a call in it is made)
        let around = self.lists_around(met.cx);
        let list = around.and_then(|k| self.tasks.lists[k].of_an_unmade_call());
        let why = match list.is_some_and(|it| self.in_a_case_within(met.cx, it)) {
            true if why == Ending::Dropped && !self.sketch => Ending::Text,
            _ => why,
        };
        let last = matches!(why, Ending::Text | Ending::Tried | Ending::Bound) && !read;
        let open = match why {
            Ending::Dropped if lists_alone && (open_goal || self.waited_for_a_match(met)) => {
                self.tasks.unmade.push(met.clone());
                return match met.lists.checked_sub(1) {
                    Some(k) => {
                        self.tasks.lists[k as usize].dropped = true;
                        go(self, met, When::Ready)
                    }
                    None => {
                        self.breaks_off_first(met)?;
                        self.not_made(met, ty, false)
                    }
                };
            }
            Ending::TooSoon => self.call_waits_for(met),
            // (to pass it over would give another term than the text with its type written)
            _ if !read && (!open_goal || in_its_words) => {
                if last {
                    self.last_words_inside(met)?;
                }
                (self.an_entry_of_no_known_form(met)).filter(|&on| !self.hangs_on_a_hole(on))
            }
            _ if !read => None,
            _ if in_its_words => self.variables_wait_for(met),
            _ => self.call_waits_for(met),
        };
        match open {
            Some(open) => Err(self.waits_in_the_end(met.cx, (met.e, met.call), met.goal, open)),
            None => go(self, met, if last { When::Last } else { When::Ready }),
        }
    }

    fn made_at(&mut self, met: Rc<Met>, goal: Goal) -> Res<Out> {
        self.when_it_can(met, goal.ty, move |el, met, when| {
            match el.make(met, when)? {
                Came::Term(out, _) if met.goal.is_some() => Ok(out),
                Came::Term(out, ty) => el.meet(met.cx, met.e, out, ty, goal),
                Came::Unmade => el.not_made(met, goal.ty, true),
                Came::No(no) => {
                    el.past_or_refused(met.cx, met, no)?;
                    el.not_made(met, goal.ty, true)
                }
            }
        })
    }

    /// What may follow a no of the call, as things stand.
    fn follows(&self, met: &Met, handed: &Handed) -> Follows {
        let open = !handed.open.is_empty() || !handed.levels.is_empty();
        let all = [
            (Follows::A_WORD, self.is_dropped(met.cx)),
            (Follows::A_SOLUTION, open),
            (Follows::A_READING, self.has_turned(met.cx)),
            (Follows::AN_ASK, handed.asks_again),
            (Follows::THE_WHOLE, self.mode.ask == Ask::UpToTheOpen),
            // (such a call waits for less than a search goes by)
            (Follows::THE_HOST, !met.tactic(self).by_hypotheses),
        ];
        Follows(all.iter().filter(|it| it.1).map(|it| it.0).sum())
    }

    /// The answer to a task, and the hash under which it is kept.
    fn answer_to(
        &mut self,
        met: &Met,
        handed: &mut Handed,
        (task, for_words): (&mut Task, bool),
    ) -> (Answer, Option<Finding>) {
        let (stands, mut bytes) = (task.stands, Vec::new());
        (task.stands.unread, task.stands.seeks) = (false, false);
        task.stands.follows.0 &= !Follows::A_READING;
        met.call.put(&mut bytes);
        task.put(&mut bytes);
        task.stands = stands;
        let turned = |it: Stands| it.follows.any(Follows::A_READING);
        let [key, more] = values::hash::wide(&bytes);
        let key = [key, more << 1 | u64::from(turned(stands))];
        let again = |it: &call::Term| {
            it.unchecked && !stands.unread || stands.seeks && !it.rests.is_empty()
        };
        // (the row's end gives words to the no that it tells)
        let later = met.row.is_some() && !for_words && met.is_closed();
        let tells = |it: &Answer| stands.seeks && it.notes.iter().any(|it| it.is == Remark::Later);
        let holds = |it: &&Answer| match &it.said {
            _ if tells(it) => false,
            Said::Term(it) => !again(it),
            Said::No(no) => !stands.seeks || later || !no.wants_advice(),
            _ => true,
        };
        let of_the_row = self
            .tasks
            .rows
            .iter()
            .filter(|it| Some(it.number) == met.row);
        let mut of_the_row = of_the_row.flat_map(|it| it.answers.iter().flatten().skip(it.earlier));
        let all = &self.tasks.answers;
        let said_no = all.said_no.get(&key).filter(|_| self.wording);
        let first = (of_the_row.find(|it| it.0 == key).map(|it| &it.1))
            .or(all.known.get(&key))
            .or(said_no.and_then(Option::as_ref));
        // (whether it asks for what it is barred from is seen only when it runs)
