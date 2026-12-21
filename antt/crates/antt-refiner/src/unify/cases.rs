
















                    && !types.contains(&Val::NONE)
                    && c.premise(j.cx, Val::NONE, types[0], types[1]) == Answer::Differs
                    return false;
                    return Some(Said::Is(false));
                    Vec::from_iter(spine.frames.iter().flat_map(|&f| m.parts(f).from(1).iter()));
                !q.differs(m, moved)
                && solve::invert(c.host.m, spine, j.cx.depth, stage).is_ok()
                && spine.frames.iter().all(|&f| c.kind(f) == Kind::App)
                (cx, m.type_of(t), Scope::empty(Lenv::NONE))
                (cx, ty, m.push_all(m.place_of(spine.head), args))
                c.host.unifier.at_the_bound.extend(it);
                false => Answer::Holds,
                if c.kind(frame) == Kind::Elim
                let (cx, ty) = extended(m, spine.id, args.len())?;
                let args =
                let case = replayed(m, con, frames);
                let con = m.con_value(ConId(data.first_con.0 + k), &fields);
                let cx = Cx::empty(Lenv::NONE);
                let it = lasting(c).filter(|_| !c.host.wording);
                let moved = replayed(m, r, &frames);
                let refuted = self.refutes(m, case, deep);
                let Some(fields) = Self::unknowns(m, t, (Some(d), k)) else {
                let types = [c.part(frame, 0), other].map(|v| c.type_of(v));
                other = c.part(other, 0);
                refuted
                return false;
                self.made.push((m.blanks_made()[0], deep));
                self.taken.pop();
                self.taken.push((t, con));
                true => Answer::Waits,
                {
                }
                };
            && !stays(self, m)
            && data.cons.iter().all(|c| c.dims == 0)
            && frames[1..].iter().all(|&f| m.kind(f) != Kind::Elim)
            && self.no_case(m, t, &frames, deep + 1)
            && Spine::of(m, v).is_some_and(|s| s.applied == 0 && s.next(m) == Some(Kind::Proj))
            *in_all += paid;
            .all(|k| {
            .all(|x| x.tag() == Tag::Var && c.aux(x) > c.aux(g))
            .filter(|&k| data.cons[k as usize].sort == sort)
            .iter()
            // (what the outer eliminators take apart is of one type on both sides, which may tell this one)
            _ => {
            beneath(m, q.rigid, &frames).is_some_and(|r| {
            c.look(j.cx, whole.depth, [whole.a, whole.b]);
            cut: false,
            cx: j.cx,
            dear = *in_all > 8 * WORK;
            dear: std::mem::take(&mut c.host.unifier.dear),
            deep
            false => solve::invert(m, &spine, self.cx.depth, Stage::Last).is_ok(),
            for &frame in frames[1..].iter().rev() {
            here.push(m.blank(id, at));
            it => of.is_none() && matches!(it, View::Record(..) | View::RecTy(..)),
            Kind::App | Kind::ExtApp | Kind::Proj | Kind::Elim
            let (before, mut other) = (c.moves(), rigid);
            let (id, v) = m.new_blank(cx, field, u32::MAX);
            let case = m.replaced(v, &[(below, record)]);
            let field = m.entry_type(ty, which, k, |_, j| own[j]);
            let in_all = c.host.unifier.paid_in_vain.entry(whole).or_default();
            let record = m.record_value(m.labels(ty), &fields);
            let refuted = self.refutes(m, case, deep + 1);
            let Some(fields) = Self::unknowns(m, below, (None, FIELDS)) else {
            let ty = m.force(ty);
            let ty = m.type_of(below);
            let whole = super::whole(c.host);
            m.every_open(below, &mut Default::default(), &mut open);
            m.kind(rigid),
            m.meter.walk(UNKNOWN);
            made: Vec::new(),
            match c.moves() == before {
            matches!(c.host.role(spine.id), Role::Free | Role::Instance)
            None => layer = c.step(layer),
            None => {
            own.push(v);
            return false;
            return false;
            return false;
            return false;
            return refuted;
            return self.differs(m, put);
            return self.refutes(m, v, deep);
            return true;
            rigid,
            self.cut = true;
            self.dear.extend(text);
            self.made.push((m.blanks_made()[0], deep + 1));
            self.made[after - 1].1
            self.taken.pop();
            self.taken.push((below, record));
            Some(false) if !question.cut => {}
            Some(folded) => (scrutinee, layer) = (c.open(folded), Val::NONE),
            Some(spine) => {
            Some(true) => _ = known.map(|it| c.host.unifier.at_the_bound.remove(&it)),
            taken: Vec::new(),
            true => t == below,
            ty,
            unknowns: made[0],
            View::Data(d, ..) => of == Some(d),
            waits: Vec::new(),
            }
            }
            }
            }
            }
            })
            })
            };
        && at_variables(c, t, j.cx.depth)
        && c.kind(g) == Kind::Var
        && matches!(
        && xs
        && xs.same(ys)
        (0..data.cons.len() as u32)
        (alike && (m.kind(f) != Kind::Elim || data_of(m, f) == data_of(m, rigid))).then_some(())?;
        (c.host.unifier.looked.replace(on) != Some(on)).then_some(())?;
        (forced == Some(true) || all < share).then_some(())?;
        (t, scrutinee) = (f, g);
        )
        .cloned();
        .filter(open)
        .get(&(stuck, rigid, c.frozen_below()))
        .host
        .in_vain
        .iter()
        .position(|&f| !matches!(m.kind(f), Kind::App | Kind::ExtApp))?;
        .then(|| (m.part(frames[first], 0), frames.split_off(first)))
        .then_some(())?;
        .unifier
        // (an operation waits for each of its operands)
        // (for the blank in question, only where the case is stuck on it again)
        // (more such may follow: is the blank forced by a part of the types that are compared?)
        // (the fields of one constructor lie side by side)
        Answer::Differs => Answer::Differs,
        Answer::Differs => Said::Is(false),
        Answer::Holds => c.premise(j.cx, types[1], t, scrutinee),
        Answer::Holds => Said::Again(j.a, j.b),
        Answer::Waits => Said::Waits(word(Blocked::StuckElimination)),
        Answer::Waits => {
        c.give_up(made);
        c.host.unifier.dear = question.dear;
        c.host.unifier.in_vain.insert((stuck, rigid, choice), waits);
        for k in 0..m.tele(ty, which).len() {
        frames.push(v);
        if deep == DEEP {
        if in_vain.is_some() && j.cx.late && paid > super::A_LOOK {
        if m.blocker(v) != Some(on) || under_cases(m, v).is_some_and(|it| taken(m, it.0)) {
        if m.kind(below) == Kind::Rigid {
        if super::stays_stuck(m, v) {
        if unknown
        if whole.ty.is_none() {
        in_vain = (forced != Some(true)).then_some(question.waits);
        in_vain = Some(Vec::new());
        let (all, began) = (share.min(2 * WORK), c.meter.spent());
        let (cx, ty, at) = match Spine::of(m, t) {
        let (d, sort) = data_of(m, frames[0]);
        let (ty, mut own, mut here) = (m.force(ty), Vec::new(), Vec::new());
        let after = self.made.partition_point(|it| it.0 <= on.0);
        let again = under_cases(m, v).is_some_and(|it| m.is_like(self.taken[0].0, it.0));
        let alike = m.is_frame(rigid) && m.header(rigid) == m.header(f);
        let below = m.principal_of(v);
        let case = m.open(case);
        let choice = c.frozen_below();
        let data = m.data(d);
        let deep = if unknown {
        let Err(met) = Conv::new(m).stand(self.cx, self.ty, v, self.rigid) else {
        let forced = c.within_its_own(all, |m| question.no_case(m, t, &frames, 0));
        let known = open.into_iter().flatten().filter(|b| b.0 < self.unknowns);
        let known = |on: &&On| !matches!(on, On::Blank(b) if b.0 >= self.unknowns);
        let made = c.blanks_made();
        let mut open = vec![Ok(on)];
        let mut question = Question {
        let new = !text.is_some_and(|it| self.dear.contains(&it));
        let on = blank.filter(|_| dear)?.id;
        let paid = c.meter.spent() - began;
        let put = m.replaced(v, &self.taken[usize::from(!again)..]);
        let Some((t, frames)) = under_cases(m, v) else {
        let Some(on) = m.blocker(v) else {
        let Some(v) = new.then(|| m.within(WORK, |m| m.force(case))).flatten() else {
        let stays = |q: &mut Self, m: &mut Machine| {
        let taken = |m: &Machine, t| self.taken.iter().any(|it| m.is_like(it.0, t));
        let text = case.waits().then(|| text_of(m, self.cx.depth, case));
        let text = text.flatten();
        let unknown = on.0 >= self.unknowns;
        let v = m.force(put);
        let whole = super::from_its_start(c.host, c.host.unifier.whole?);
        m.meter.probe();
        match beneath(c, layer, &frames).filter(|&it| c.force(it) == scrutinee) {
        match forced {
        match m.view(ty) {
        met.is_empty()
        None => c.kind(t) == Kind::Rigid,
        return (c.is_cut() || !c.is_wanted(on)).then_some(Said::Again(j.met[0], j.met[1]));
        return c.alike(stuck, rigid).then_some(Said::GoesOn);
        rigid = m.part(rigid, 0);
        rigid = m.part(rigid, 0);
        self.waits.extend(known.map(On::Blank));
        self.waits.extend(met.iter().filter(known));
        Some(here)
        Some(spine) => {
        Spine::of(m, t).is_some_and(|spine| match unknown {
        v = m.part(v, 0);
        v = m.part(v, 0);
        waits.iter().for_each(|&on| c.note(on));
        {
        || data.sorts[sort as usize].indices.is_empty()
        || ty.as_universe().is_some()
        || ty.stuck() && c.blocker(ty).is_none();
        || ty.tag() == Tag::Data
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
        }) && plain(m, &frames)
        };
        };
        };
        };
        };
        };
        };
        };
    (!types.contains(&Val::NONE)).then_some(())?;
    (!v.meta()).then(|| m.read(&ren, v).ok())?
    (DataId(m.aux(part)), m.aux(elim))
    (m.kind(frames[first]) == Kind::Elim)
    (read && head && is_named(c, rigid) && plain(c, &frames)).then_some(())?;
    (ren.prefix, ren.src, ren.dst, ren.stamp) = (depth, depth, depth, m.stamp());
    // (a question that found nothing is asked again when a blank on which a case waited has been solved)
    // (the run for words computes what the run that decides has left to the kernel, and gets no further for it)
    // as the other side has it, and short of the variables that both are applied to
    /// blanks from here on are unknowns
    /// cases whose head forms alone take more than that
    /// from which blank on they were made how deep in cases, ascending
    /// it has met such a case
    /// No constructor in the place of `t` makes `t` under these frames equal to the rigid side.
    /// Unknowns for the entries of a telescope of the type of `t`, a blank at variables or a call: made in its own context.
    /// what stands for a stuck value in the case in hand
    [rigid, met]: [Val; 2],
    c: &mut C,
    cut: bool,
    cx: conv::Cx,
    data.info().plain
    dear: Set<Tm>,
    fn differs(&mut self, m: &mut Machine, v: Val) -> bool {
    fn no_case(&mut self, m: &mut Machine, t: Val, frames: &[Val], deep: u32) -> bool {
    fn refutes(&mut self, m: &mut Machine, case: Val, deep: u32) -> bool {
    fn unknowns(m: &mut Machine, t: Val, (of, which): (Option<DataId>, u32)) -> Option<Vec<Val>> {
    for &f in frames.iter().rev() {
    frames.iter().fold(on, |v, &f| m.replay(f, v))
    frames.reverse();
    if blank.is_none() {
    if in_vain.is_none() {
    if known.is_some() && c.host.wording {
    if let (View::App(f, xs), View::App(g, ys)) = (c.view(t), c.view(scrutinee))
    if let Some(waits) = in_vain {
    j: Judgment,
    let (blank, stage) = (Spine::of(c, t), c.host.stage());
    let (d, sort) = data_of(m, frames[0]);
    let (mut t, mut scrutinee, mut layer) = (t, scrutinee, met);
    let (t, frames) = under_cases(c, stuck)?;
    let answer = match c.premise(j.cx, Val::NONE, types[0], types[1]) {
    let data = m.data(d);
    let first = frames
    let head = match &blank {
    let known = known.filter(|it| c.host.unifier.at_the_bound.contains(it));
    let known = met_before.then(|| lasting(c)).flatten();
    let lasting = |c: &mut C| text_of(c, j.cx.depth, rigid).map(|t| c.keep_term(t));
    let met_before = in_vain.is_none() && !c.host.unifier.at_the_bound.is_empty();
    let mut dear = false;
    let mut frames = Vec::new();
    let mut in_vain = c
    let mut ren = Ren::own(Cx::empty(Lenv::NONE));
    let open = |waits: &&Vec<On>| waits.iter().all(|&on| c.is_open(on));
    let part = m.elim_part(m.part(elim, 1), None);
    let read = ty == Val::NONE
    let scrutinee = beneath(c, rigid, &frames)?;
    let ty = c.type_of_pair(j).unwrap_or(Val::NONE);
    let types = [t, scrutinee].map(|v| c.type_of(v));
    m.is_frame(v)
    made: Vec<(u32, u32)>,
    matches!(m.kind_of(rigid), Some(Kind::Var | Kind::Rigid))
    rigid: Val,
    share: u64,
    Some(match answer {
    Some(rigid)
    stuck: Val,
    taken: Vec<(Val, Val)>,
    ty: Val,
    unknowns: u32,
    waits: Vec<On>,
    while layer.waits() {
    while m.is_frame(rigid)
    while m.is_frame(v) && m.kind(v) != Kind::Elim {
    while m.is_frame(v) {
    {
    {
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
    };
    };
) -> Option<Said> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A blank under an eliminator is what the other side is stuck on, where no constructor fits (s5 §5.3).
/// `share`: if it is less than a question may take, a no is not noted.
/// Every value of the sort is a constructor or stuck, as far as these frames can tell.
/// frames from there on, the innermost first.
/// It is stuck on a variable or a name, which it applies, projects or eliminates.
/// Of a stuck value whose innermost frame that is no application is an eliminator's: what it eliminates, and the
/// The value as it is written, if no blank stands in it.
/// The work that a case's head form may take, and a question twice that; how deep cases inside cases are gone into.
/// What `rigid` has under frames of these kinds, if it ends in such.
/// What an unknown counts for, which is held until the task ends.
const DEEP: u32 = 16;
const UNKNOWN: u64 = 16;
const WORK: u64 = 200_000;
fn data_of(m: &mut Machine, elim: Val) -> (DataId, u32) {
fn is_named(m: &Machine, mut rigid: Val) -> bool {
fn plain(m: &mut Machine, frames: &[Val]) -> bool {
fn replayed(m: &mut Machine, on: Val, frames: &[Val]) -> Val {
fn text_of(m: &mut Machine, depth: u32, v: Val) -> Option<Tm> {
impl Question {
pub fn beneath(m: &mut Machine, mut rigid: Val, frames: &[Val]) -> Option<Val> {
pub fn invert(
pub fn is_eliminated(m: &Machine, mut v: Val) -> bool {
pub fn under_cases(m: &Machine, mut v: Val) -> Option<(Val, Vec<Val>)> {
struct Question {
use antt_tree::finding::Blocked;
use antt_values::conv::{self, Answer, Conv, Judgment, On, Said};
use antt_values::cube::FIELDS;
use antt_values::hash::Set;
use antt_values::{ConId, Cx, DataId, Kind, Lenv, Machine, Ren, Scope, Tag, Tm, Val, View};
use crate::wait::{Role, Stage};
use super::solve::{self, at_variables, extended};
use super::{C, Spine, word};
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
