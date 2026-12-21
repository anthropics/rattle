// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A blank under an eliminator is what the other side is stuck on, where no constructor fits (s5 §5.3).

use super::solve::{self, at_variables, extended};
use super::{C, Spine, word};
use crate::wait::{Role, Stage};
use antt_tree::finding::Blocked;
use antt_values::conv::{self, Answer, Conv, Judgment, On, Said};
use antt_values::cube::FIELDS;
use antt_values::hash::Set;
use antt_values::{ConId, Cx, DataId, Kind, Lenv, Machine, Ren, Scope, Tag, Tm, Val, View};

/// The work that a case's head form may take, and a question twice that; how deep cases inside cases are gone into.
const WORK: u64 = 200_000;
const DEEP: u32 = 16;
/// What an unknown counts for, which is held until the task ends.
const UNKNOWN: u64 = 16;

/// Of a stuck value whose innermost frame that is no application is an eliminator's: what it eliminates, and the
/// frames from there on, the innermost first.
pub fn under_cases(m: &Machine, mut v: Val) -> Option<(Val, Vec<Val>)> {
    let mut frames = Vec::new();
    while m.is_frame(v) {
        frames.push(v);
        v = m.part(v, 0);
    }
    frames.reverse();
    let first = frames
        .iter()
        .position(|&f| !matches!(m.kind(f), Kind::App | Kind::ExtApp))?;
    (m.kind(frames[first]) == Kind::Elim)
        .then(|| (m.part(frames[first], 0), frames.split_off(first)))
}

pub fn is_eliminated(m: &Machine, mut v: Val) -> bool {
    while m.is_frame(v) && m.kind(v) != Kind::Elim {
        v = m.part(v, 0);
    }
    m.is_frame(v)
}

fn data_of(m: &mut Machine, elim: Val) -> (DataId, u32) {
    let part = m.elim_part(m.part(elim, 1), None);
    (DataId(m.aux(part)), m.aux(elim))
}

/// Every value of the sort is a constructor or stuck, as far as these frames can tell.
fn plain(m: &mut Machine, frames: &[Val]) -> bool {
    let (d, sort) = data_of(m, frames[0]);
    let data = m.data(d);
    data.info().plain
        || data.sorts[sort as usize].indices.is_empty()
            && data.cons.iter().all(|c| c.dims == 0)
            && frames[1..].iter().all(|&f| m.kind(f) != Kind::Elim)
}

/// It is stuck on a variable or a name, which it applies, projects or eliminates.
fn is_named(m: &Machine, mut rigid: Val) -> bool {
    while m.is_frame(rigid)
        && matches!(
            m.kind(rigid),
            Kind::App | Kind::ExtApp | Kind::Proj | Kind::Elim
        )
    {
        rigid = m.part(rigid, 0);
    }
    matches!(m.kind_of(rigid), Some(Kind::Var | Kind::Rigid))
}

/// What `rigid` has under frames of these kinds, if it ends in such.
pub fn beneath(m: &mut Machine, mut rigid: Val, frames: &[Val]) -> Option<Val> {
    for &f in frames.iter().rev() {
        let alike = m.is_frame(rigid) && m.header(rigid) == m.header(f);
        (alike && (m.kind(f) != Kind::Elim || data_of(m, f) == data_of(m, rigid))).then_some(())?;
        rigid = m.part(rigid, 0);
    }
    Some(rigid)
}

fn replayed(m: &mut Machine, on: Val, frames: &[Val]) -> Val {
    frames.iter().fold(on, |v, &f| m.replay(f, v))
}

struct Question {
    cx: conv::Cx,
    ty: Val,
    rigid: Val,
    /// blanks from here on are unknowns
    unknowns: u32,
    /// from which blank on they were made how deep in cases, ascending
    made: Vec<(u32, u32)>,
    /// what stands for a stuck value in the case in hand
    taken: Vec<(Val, Val)>,
    waits: Vec<On>,
    /// cases whose head forms alone take more than that
    dear: Set<Tm>,
    /// it has met such a case
    cut: bool,
}

/// The value as it is written, if no blank stands in it.
fn text_of(m: &mut Machine, depth: u32, v: Val) -> Option<Tm> {
    let mut ren = Ren::own(Cx::empty(Lenv::NONE));
    (ren.prefix, ren.src, ren.dst, ren.stamp) = (depth, depth, depth, m.stamp());
    (!v.meta()).then(|| m.read(&ren, v).ok())?
}

impl Question {
    fn differs(&mut self, m: &mut Machine, v: Val) -> bool {
        let Err(met) = Conv::new(m).stand(self.cx, self.ty, v, self.rigid) else {
            return false;
        };
        let known = |on: &&On| !matches!(on, On::Blank(b) if b.0 >= self.unknowns);
        self.waits.extend(met.iter().filter(known));
        met.is_empty()
    }

    /// Unknowns for the entries of a telescope of the type of `t`, a blank at variables or a call: made in its own context.
    fn unknowns(m: &mut Machine, t: Val, (of, which): (Option<DataId>, u32)) -> Option<Vec<Val>> {
        let (cx, ty, at) = match Spine::of(m, t) {
            Some(spine) => {
                let args =
                    Vec::from_iter(spine.frames.iter().flat_map(|&f| m.parts(f).from(1).iter()));
                let (cx, ty) = extended(m, spine.id, args.len())?;
                (cx, ty, m.push_all(m.place_of(spine.head), args))
            }
            None => {
                let cx = Cx::empty(Lenv::NONE);
                (cx, m.type_of(t), Scope::empty(Lenv::NONE))
            }
        };
        let (ty, mut own, mut here) = (m.force(ty), Vec::new(), Vec::new());
        match m.view(ty) {
            View::Data(d, ..) => of == Some(d),
            it => of.is_none() && matches!(it, View::Record(..) | View::RecTy(..)),
        }
        .then_some(())?;
        for k in 0..m.tele(ty, which).len() {
            let field = m.entry_type(ty, which, k, |_, j| own[j]);
            m.meter.walk(UNKNOWN);
            let (id, v) = m.new_blank(cx, field, u32::MAX);
            own.push(v);
            here.push(m.blank(id, at));
        }
        Some(here)
    }

    /// No constructor in the place of `t` makes `t` under these frames equal to the rigid side.
    fn no_case(&mut self, m: &mut Machine, t: Val, frames: &[Val], deep: u32) -> bool {
        let (d, sort) = data_of(m, frames[0]);
        let data = m.data(d);
        (0..data.cons.len() as u32)
            .filter(|&k| data.cons[k as usize].sort == sort)
            .all(|k| {
                self.made.push((m.blanks_made()[0], deep));
                let Some(fields) = Self::unknowns(m, t, (Some(d), k)) else {
                    return false;
                };
                let con = m.con_value(ConId(data.first_con.0 + k), &fields);
                self.taken.push((t, con));
                let case = replayed(m, con, frames);
                let refuted = self.refutes(m, case, deep);
                self.taken.pop();
                refuted
            })
    }

    fn refutes(&mut self, m: &mut Machine, case: Val, deep: u32) -> bool {
        m.meter.probe();
        let case = m.open(case);
        let text = case.waits().then(|| text_of(m, self.cx.depth, case));
        let text = text.flatten();
        let new = !text.is_some_and(|it| self.dear.contains(&it));
        let Some(v) = new.then(|| m.within(WORK, |m| m.force(case))).flatten() else {
            self.dear.extend(text);
            self.cut = true;
            return false;
        };
        // (for the blank in question, only where the case is stuck on it again)
        let again = under_cases(m, v).is_some_and(|it| m.is_like(self.taken[0].0, it.0));
        let put = m.replaced(v, &self.taken[usize::from(!again)..]);
        let Some(on) = m.blocker(v) else {
            return self.differs(m, put);
        };
        let v = m.force(put);
        let taken = |m: &Machine, t| self.taken.iter().any(|it| m.is_like(it.0, t));
        if m.blocker(v) != Some(on) || under_cases(m, v).is_some_and(|it| taken(m, it.0)) {
            return self.refutes(m, v, deep);
        }
        if super::stays_stuck(m, v) {
            return true;
        }
        let below = m.principal_of(v);
