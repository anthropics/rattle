// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Values back to the session's terms, to be shown: closures are entered, and a face is put into what stands under it.

use super::calls::{Asked, WrittenCalls};
use super::lets::Variables;
use super::proofs::Proofs;
use crate::elab::termmap::{Uncounted, map_nodes_of_a_graph};
use crate::hash::{Map, Set};
use antt_terms::Globals;
use antt_terms::globals::DefBody;
use antt_terms::level::{Level, LevelParam};
use antt_terms::native::Field;
use antt_terms::syntax::{
    ConRef, DataId, DefId, Ix, LevelArgs, LevelId, Lit, MetaId, Name, RecordId, SortRef, Terms, Tm,
    TmId,
};
use antt_text::readback::Stands;
use antt_values::globals::Extension;
use antt_values::{self as new, Kind, Lenv, Machine, Run, Scope, Subst, Tag, Val, View};
use std::cell::{Cell, RefCell};
use std::sync::Arc;

/// The level of the first metavariable.
pub(crate) const METAS: u32 = 1 << 28;

/// How many units of the machine's work a step of a reading is.
pub(crate) const A_STEP: u64 = 2;
/// About the bytes that a value takes once it is written.
const A_NODE: usize = 40;

pub(crate) struct Reader<'a, 'h> {
    pub(crate) m: &'a mut Machine<'h>,
    pub(crate) g: &'a Globals,
    pub(crate) ts: &'a Terms,
    names: Map<new::Name, Name>,
    levels: Map<new::Level, LevelId>,
    /// the machine's terms for those with no metavariable
    taken: Map<TmId, new::Tm>,
    /// those known to hold one; and the values of such terms, by scope
    open: Set<TmId>,
    values: Map<(Scope, TmId), Val>,
    pub(super) metas: super::metas::Metas,
    /// a number for the faces under which the reading stands, and the last that was given
    pub(super) face: (u32, u32),
    /// a computed form has shown something else than a call as it stood
    pub(crate) moved: bool,
    /// what a frame came to that waited for what is below it
    came_to: Map<Val, Val>,
    /// the variables that ways to a refusal have bound, each with its type and the place after the one around it
    pub(super) bound: Vec<(new::Name, Val, u32)>,
    /// what had been spent at the last successor of a numeral, and what these have been let off
    successors: (u64, u64),
    /// values read since they were last weighed
    read: u16,
    /// a reading is under way that has a share of its steps alone
    pub(crate) has_a_share: bool,
    /// no term that it is given holds a metavariable, so none is searched for one
    pub(crate) meets_no_meta: bool,
    pub(super) so_far: &'a super::SoFar,
    /// of a data declaration that the session does not hold: each constructor's name and its sort's
    pub(super) own_names: Vec<[String; 2]>,
}

/// How many variables there are, and the count of steps after which everything is left out.
#[derive(Clone, Copy)]
pub(crate) struct Q {
    pub(crate) lvl: u32,
    pub(crate) until: u64,
    /// beneath how many constructors of one field the reading stands
    pub(crate) links: u32,
}

impl Q {
    pub(crate) fn new(lvl: u32) -> Q {
        let (until, links) = (u64::MAX, 0);
        Q { lvl, until, links }
    }

    pub(crate) fn bind(self) -> Q {
        let lvl = self.lvl + 1;
        Q { lvl, ..self }
    }

    pub(crate) fn until(self, until: u64) -> Q {
        Q { until, ..self }
    }

    pub(crate) fn within(self, until: u64) -> Q {
        self.until(until.min(self.until))
    }
}

/// A head form. `glued`: a reference as it stands, which has not been asked what it unfolds to.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) struct Whnf {
    pub(crate) v: Val,
    pub(crate) glued: bool,
}

#[derive(Clone, Copy)]
pub(crate) enum Frame {
    App(Val),
    Proj(new::Name),
    /// the elimination itself: its dimensions are its parts from 1 on
    ExtApp(Val),
    Elim(Val),
}

/// A neutral or a folded call: a variable, a reference or a stuck form of the cube, under frames.
#[derive(Clone)]
pub(crate) struct Spine {
    /// of a reference, the object that holds its first arguments
    pub(crate) head: Val,
    pub(crate) frames: Vec<Frame>,
    /// the object that holds each frame, and the argument's place there
    holders: Vec<(Val, u32)>,
}

impl Spine {
    /// Where the type of the argument that is frame `k` is to be had.
    pub(crate) fn at(&self, k: usize) -> At<'static> {
        At::Arg(self.holders[k].0, self.holders[k].1)
    }

    /// How many of the first frames are arguments.
    pub(crate) fn arguments(&self) -> usize {
        let is = |it: &&Frame| matches!(it, Frame::App(_));
        self.frames.iter().take_while(is).count()
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Unfolding {
    Nothing,
    Everything,
}

#[derive(Clone, Copy)]
pub(crate) struct How<'a> {
    pub(crate) unfolding: Unfolding,
    /// the own arguments of an eliminator are read folded
    pub(crate) eliminators_as_written: bool,
    /// set if calls are opened by the rule of the computed goal, with where the value stands
    pub(crate) calls: Option<Stands>,
    pub(crate) written: Option<&'a Written>,
    pub(crate) asked: Option<&'a Asked<'a>>,
    pub(crate) written_calls: Option<&'a WrittenCalls<'a>>,
    /// this stuck value is read as it stands; it holds for the value alone
    pub(crate) as_it_stands: bool,
    pub(crate) within: Option<&'a Within<'a>>,
    /// where nothing else is unfolded: solved metavariables are read through, but for these
    pub(crate) solved_except: Option<&'a [MetaId]>,
    pub(crate) variables: Option<Variables<'a>>,
    pub(crate) sharing: Option<&'a super::share::Sharing>,
    /// `sharing` has been told of this value; it holds for the value alone
    pub(crate) in_position: bool,
    /// the definitions whose calls are read through
    pub(crate) names_through: Option<&'a dyn Fn(DefId) -> bool>,
}

impl From<Unfolding> for How<'_> {
    fn from(unfolding: Unfolding) -> Self {
        How {
            unfolding,
            eliminators_as_written: false,
            calls: None,
            written: None,
            asked: None,
            written_calls: None,
            as_it_stands: false,
            within: None,
            solved_except: None,
            variables: None,
            sharing: None,
            in_position: false,
            names_through: None,
        }
    }
}

impl<'a> How<'a> {
    /// While a reading checks that a form can be written: the cell to set if it cannot.
    pub(crate) fn checks(&self) -> Option<(&'a Cell<bool>, &'a WrittenCalls<'a>)> {
        let counting = self.asked?.counting.as_ref().filter(|it| !it.get());
        counting.zip(self.written_calls)
    }

    /// Which arguments of `head` a reading passes over that only counts words.
    pub(crate) fn uncounted(&self, head: Tm) -> u64 {
        let counts = (self.asked).is_some_and(|it| it.counting.as_ref().is_some_and(Cell::get));
        (self.written_calls.filter(|_| counts)).map_or(0, |calls| calls.left_out(head))
    }

    pub(crate) fn for_an_eliminators_own(&self) -> How<'a> {
        How {
            written: self.within.and_then(|it| it.own),
            ..Unfolding::Nothing.into()
        }
    }
}

/// What a reading as a graph has written, by value and depth; but for the forms that the type of their place has a hand in.
#[derive(Default)]
pub(crate) struct Written {
    pub(super) terms: RefCell<Map<(Val, u32), TmId>>,
    /// such a form is kept if it used nothing of its place; else it is read once more where it is met again, with no type asked for
    pub(super) by_places: bool,
    /// how many λs have bound their variable at a type that came down from the place of a form that is being read
    pub(super) by_the_place: Cell<u64>,
    pub(super) for_a_place: RefCell<Set<(Val, u32)>>,
}

/// What one reading may still read, and which calls it may leave folded.
pub(crate) struct Within<'a> {
    /// one more than the values that may still be read; 0 once the room has ended
    pub(crate) room: Cell<u64>,
    pub(crate) proofs: Option<&'a Proofs<'a>>,
    /// the eliminators' own arguments are read as one graph
    pub(crate) own: Option<&'a Written>,
    pub(crate) fired: Option<&'a super::fired::FiredCalls<'a>>,
    /// the reading ends at what is no constructor, record or literal, and this is set
    pub(crate) data_alone: Option<Cell<bool>>,
    /// what a value costs, in steps of the task's limit, beside the work of reading it
    pub(crate) price: u64,
}

impl Within<'_> {
    pub(crate) fn room(room: u64) -> Self {
        let (proofs, own, fired) = (None, None, None);
        Within {
            room: room.into(),
            proofs,
            own,
            fired,
            data_alone: None,
            price: 0,
        }
    }
}

/// Where the type of a value is to be had. It is worked out where a λ is met, whose variable takes its boundaries from it.
#[derive(Clone, Copy)]
pub(crate) enum At<'a> {
    Unknown,
    Type(Val),
    /// the codomain of this Π at this argument
    Cod(Val, Val),
    Applied(&'a At<'a>, Val),
    /// the body of a `⟨i⟩`
    Layer(&'a At<'a>, Val),
    /// the operand of an `in_s`
    Base(&'a At<'a>),
    /// part `k` of this record or constructor
    Part(&'a At<'a>, Val, usize),
    /// argument `k` of this application or constant
    Arg(Val, u32),
    Under(&'a At<'a>, Subst),
}

impl<'a> At<'a> {
    pub(crate) fn part(&'a self, inner: impl FnOnce(&'a At<'a>) -> At<'a>) -> At<'a> {
        match self {
            At::Unknown => At::Unknown,
            known => inner(known),
        }
    }
}

impl<'a, 'h> Reader<'a, 'h> {
    pub(super) fn new(g: &'a Globals, m: &'a mut Machine<'h>, so_far: &'a super::SoFar) -> Self {
        m.names_lines = true;
        Reader {
            m,
            g,
            ts: g.terms(),
            names: Map::default(),
            levels: Map::default(),
            taken: Map::default(),
            open: Set::default(),
            values: Map::default(),
            metas: Default::default(),
            face: (0, 0),
            moved: false,
            came_to: Map::default(),
            bound: Vec::new(),
            successors: (0, 0),
            read: 0,
            has_a_share: false,
            meets_no_meta: false,
            so_far,
            own_names: Vec::new(),
        }
    }

    /// All that the task has read.
    pub(crate) fn reads(&mut self) -> std::cell::Ref<'a, antt_terms::trace::Trace> {
        super::note_reads(self.g, self.m, self.so_far);
        std::cell::Ref::map(self.so_far.0.borrow(), |it| &it.0)
    }

    /// As far as [`Self::reads`] has been asked.
    pub(crate) fn reads_noted(&self) -> std::cell::Ref<'a, antt_terms::trace::Trace> {
        std::cell::Ref::map(self.so_far.0.borrow(), |it| &it.0)
    }

    pub(crate) fn steps(&self) -> u64 {
        self.m.meter.spent().saturating_sub(self.successors.1) / A_STEP
    }

    /// A numeral is tidied, copied and printed as one thing: opened and read, a successor counts for half a step.
    #[expect(clippy::disallowed_methods, reason = "the value holds it")]
    pub(super) fn note_a_successor(&mut self, con: ConRef) {
        let shape = self.g.data(con.data).and_then(antt_text::copy::unary_shape);
        if shape.is_some_and(|it| it.1 == con.con) {
            let (now, (since, off)) = (self.m.meter.spent(), self.successors);
            let its = now.saturating_sub(since).min(A_STEP + 1);
            self.successors = (now, off + its.saturating_sub(A_STEP / 2));
        }
    }

    /// It checks the stack too.
    #[inline(always)]
    pub(crate) fn step(&mut self) {
        self.m.meter.tick(A_STEP - 1);
        self.read = self.read.wrapping_add(1);
        if self.read == 0 {
            self.m.holds_beside(A_NODE << 16);
        }
        self.m.deeper();
    }

    /// The machine's term for `t`, and the values of the further variables that stand for its metavariables; `full`: their solutions.
    pub(super) fn taken(&mut self, t: TmId, full: bool) -> (new::Tm, Vec<Val>) {
        if self.meets_no_meta {
            return (self.by_its_parts(t), Vec::new());
        }
        let (ts, mut own) = (self.ts, Vec::new());
        let (mut todo, mut seen) = (vec![t], Set::new());
        while let Some(it) = todo.pop() {
            if !self.taken.contains_key(&it) && seen.insert(it) {
                own.extend(if let Tm::Meta(m) = ts.get(it) {
                    Some(m)
                } else {
                    None
                });
                ts.each_child(it, &mut |part| todo.push(part));
            }
        }
        own.sort_by_key(|m| m.0);
        own.dedup();
        let free = &mut Uncounted::in_a_task(self.g.limits().stack);
        let more = own.len() as u32;
        let put = &mut |_: &mut _, under, t| match ts.get(t) {
            Tm::Var(i) if i.0 >= under => Some(ts.add(Tm::Var(Ix(i.0 + more)))),
            Tm::Meta(m) => {
                let k = own.binary_search_by_key(&m.0, |it| it.0).expect("listed");
                Some(ts.add(Tm::Var(Ix(under + k as u32))))
            }
            _ => None,
        };
        let t = if more == 0 {
            t
        } else {
            map_nodes_of_a_graph(ts, free, t, false, put)
        };
        let values = own.iter().rev().map(|&m| self.meta_as(m, full)).collect();
        (self.by_its_parts(t), values)
    }

    /// Each application, constructor, record and projection is made of its parts, which are kept: a walk down a term takes each part again.
    fn by_its_parts(&mut self, whole: TmId) -> new::Tm {
        let (ts, star) = (self.ts, self.ts.add(Tm::Prf));
        let (mut todo, mut order, mut asked) = (vec![(whole, false)], Vec::new(), Vec::new());
        let mut seen = Set::new();
        while let Some((t, done)) = todo.pop() {
            if done {
                order.push(t);
            } else if !self.taken.contains_key(&t) && seen.insert(t) {
                let parts = ts.children(t);
                match ts.get(t) {
                    Tm::App(..) => {}
                    Tm::Con(..) | Tm::Rec(_) | Tm::Proj(..) if !parts.is_empty() => {
                        asked.push((t, ts.rebuild(t, &vec![star; parts.len()])))
                    }
                    _ => {
                        asked.push((t, t));
                        continue;
                    }
                }
                todo.push((t, true));
                todo.extend(parts.into_iter().map(|it| (it, false)));
            }
        }
        let forms = super::taken(self.g, self.m, &Vec::from_iter(asked.iter().map(|it| it.1)));
        self.taken.extend(asked.iter().map(|it| it.0).zip(forms));
        for t in order {
            let parts = Vec::from_iter(ts.children(t).iter().map(|it| self.taken[it]));
            let made = match self.taken.get(&t) {
                Some(&form) => self.m.out().remake(form, &parts),
                None => self.m.out().app(parts[0], &parts[1..]),
            };
            self.taken.insert(t, made);
        }
        self.taken[&whole]
    }

    /// Whether it holds a metavariable.
    fn is_open(&mut self, whole: TmId) -> bool {
        let (ts, mut todo, mut seen) = (self.ts, vec![(whole, false)], Set::new());
        while let Some((t, done)) = todo.pop() {
            if done {
                let mut open = matches!(ts.get(t), Tm::Meta(_));
                ts.each_child(t, &mut |it| open |= self.open.contains(&it));
                self.open.extend(open.then_some(t));
            } else if !self.taken.contains_key(&t) && !self.open.contains(&t) && seen.insert(t) {
                todo.push((t, true));
                ts.each_child(t, &mut |it| todo.push((it, false)));
            }
        }
        self.open.contains(&whole)
    }

    /// [`Self::taken`]; but a form that binds nothing and holds a metavariable stands over the values of its parts.
    fn over_its_parts(&mut self, at: Scope, t: TmId) -> (new::Tm, Vec<Val>) {
        let ts = self.ts;
        if !matches!(
            ts.get(t),
            Tm::App(..) | Tm::Con(..) | Tm::Rec(_) | Tm::Proj(..)
        ) || self.meets_no_meta
            || !self.is_open(t)
        {
            return self.taken(t, false);
        }
        self.m.deeper();
        let (mut head, mut spine) = (t, Vec::new());
        while let Tm::App(f, a) = ts.get(head) {
            spine.push(a);
            head = f;
        }
