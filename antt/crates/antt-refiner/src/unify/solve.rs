// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A blank at a pattern takes the other side (s5 §5.3, conditions 1 to 5).

use super::scan;
use super::{C, Spine, UNDER_FACE, record, word};
use super::{Compared, Problem};
use crate::El;
use crate::told;
use crate::wait::{On, Role, Stage};
use antt_tree::finding::Blocked;
use antt_tree::finding::parts::{Solvers, Sortless};
use antt_tree::made::Doing;
use antt_values::conv::{self, Answer, Conv, Judgment, Said};
use antt_values::hash::Set;
use antt_values::view::{Sort, within};
use antt_values::{
    At, Binder, BlankId, Cx, Entry, Kind, Level, Machine, Name, Node, Ren, Stop, Tag, Tm, Val,
    View, Way,
};

pub enum Tried {
    Said(Said),
    Waits(u8),
    Refused(Solvers),
}

fn waits(why: Blocked) -> Tried {
    Tried::Waits(word(why))
}

/// The inverse of a spine.
pub struct Inverse {
    pub ren: Ren,
    /// variables in hand that have no place of their own
    pub repeated: Vec<u32>,
    /// the places at which they stand
    places: Vec<u32>,
    /// variables that have lost their places for what their types name, with these places, in this context
    resting: (Vec<(u32, u32)>, Cx),
}

impl Inverse {
    /// The variable is repeated, and gets no place back.
    pub fn has_no_place_for(&self, l: u32) -> bool {
        self.repeated.contains(&l) && self.resting.0.iter().all(|it| it.0 != l)
    }

    /// The variable has no place of its own, but it or a field of it stands in the spine.
    pub fn sees_some_of(&self, m: &Machine, l: u32) -> bool {
        self.repeated.contains(&l) || (self.ren.fields.iter()).any(|f| projected(m, f.0) == Some(l))
    }
}

/// What the applications apply to, each with the node that abstracts it.
fn arguments(m: &Machine, spine: &Spine) -> Vec<(Val, bool)> {
    let each = |&f: &Val| {
        m.parts(f)
            .from(1)
            .iter()
            .map(move |x| (x, m.kind(f) == Kind::ExtApp))
    };
    spine.frames[..spine.applied]
        .iter()
        .flat_map(each)
        .collect()
}

/// The variable of which the value is a field, however deep.
fn projected(m: &Machine, mut v: Val) -> Option<u32> {
    while let View::Proj(below, _) = m.view(v) {
        v = below;
    }
    match m.view(v) {
        View::Var(l) => Some(l),
        _ => None,
    }
}

/// The labels by which a field is reached from its variable.
fn path_of(m: &Machine, mut field: Val) -> Vec<Name> {
    let mut all = Vec::new();
    while let View::Proj(below, label) = m.view(field) {
        all.push(label);
        field = below;
    }
    all.reverse();
    all
}

/// What stands at a place of a spine, as far as it is computed to tell whether it is a variable.
pub fn as_an_entry(c: &mut Machine, x: Val, stage: Stage) -> Val {
    c.meter.probe();
    let x = c.open(x);
    let x = if stage > Stage::Walk {
        c.force(x)
    } else {
        c.a_few_steps(x)
    };
    short(c, x, stage)
}

/// Of `λ x̄. f x̄`: f.
fn short(c: &mut Machine, v: Val, stage: Stage) -> Val {
    let View::Lam(..) = c.view(v) else { return v };
    let (terms, (k, body)) = (c.terms, c.terms.lams(c.text_in(v)));
    match terms.app(body) {
        Some((f, args))
            if (args.iter().map(|&a| terms.var(a))).eq((0..k).rev().map(Some))
                && !terms.mentions(f, 0, k) =>
        {
            let f = c.eval_with(c.scope_of(v), &vec![Val::STAR; k as usize], f);
            as_an_entry(c, f, stage)
        }
        _ => v,
    }
}

/// Err: why the spine is no pattern. What may change that is noted.
pub fn invert(c: &mut Machine, spine: &Spine, depth: u32, stage: Stage) -> Result<Inverse, u8> {
    let (own, at) = (c.row(spine.id).cx, c.place_of(spine.head));
    if at.lv != own.env.lv {
        return Err(word(Blocked::UnfoldedSince));
    }
    let shared = c.count(c.common(own.env.list, at.list));
    // (past the depth in hand what is shared is lets and proofs, and the reading binds its own variables)
    let prefix = shared.min(depth);
    let applied = arguments(c, spine);
    let mut ren = Ren::bare(own);
    (ren.env, ren.prefix, ren.occurs, ren.bars) =
        (at.list, prefix, Some(spine.id), Some(Vec::new()));
    (ren.src, ren.dst, ren.stamp) = (depth, own.depth + applied.len() as u32, c.stamp());
    let (mut repeated, mut places) = (Vec::new(), Vec::new());
    let placed = c.placed(spine.id, at.list, prefix);
    let entries = c.entries_at(own, placed.iter().map(|it| it.0));
    let all = (placed.into_iter()).chain((own.depth..).zip(applied.iter().map(|it| it.0)));
    for ((to, x), entry) in all.zip(entries.into_iter().chain(std::iter::repeat(Entry::Var))) {
        if !binds(entry) {
            continue;
        }
        let x = as_an_entry(c, x, stage);
        match c.view(x) {
            View::Var(l) | View::Dim(l) | View::CofVar(l) => {
                // (where the blank's context has a let, another context has this variable)
                if l < ren.prefix && !binds(c.entry_at(own, l)) {
                    lower(c, &mut ren, own, l);
                }
                let first = if l < ren.prefix {
                    Some(l)
                } else {
                    c.send(&mut ren, x, to)
                };
                if let Some(first) = first {
                    if x.tag() != Tag::Var {
                        return Err(if to < own.depth {
                            UNDER_FACE
                        } else {
                            word(Blocked::NonLinear)
                        });
                    }
                    repeated.push(l);
                    places.extend([first, to]);
                }
            }
            _ if entry != Entry::Var => return Err(UNDER_FACE),
            View::Proj(..) if projected(c, x).is_some() => ren.fields.push((x, to)),
            view => {
                if let Some(b) = c.blocker(x) {
                    c.note(conv::On::Blank(b));
                }
                let proof = matches!(view, View::Star);
                return Err(word(if proof {
                    Blocked::NotInvertible
                } else {
                    Blocked::NotAPattern
                }));
            }
        }
    }
    // a field has a place if neither its variable nor a field above or below it stands beside it
    let fields = std::mem::take(&mut ren.fields);
    for (k, &(x, to)) in fields.iter().enumerate() {
        let p = projected(c, x).expect("a field");
        let meets = |(i, &(y, _)): (usize, &(Val, u32))| {
            let alike = || {
                path_of(c, x)
                    .iter()
                    .zip(path_of(c, y))
                    .all(|it| *it.0 == it.1)
            };
            i != k && projected(c, y) == Some(p) && alike()
        };
        let seen = |_: &u32| p >= ren.prefix || binds(c.entry_at(own, p));
        match ren.level(p).filter(seen) {
            Some(first) => places.extend([first, to]),
            None if fields.iter().enumerate().any(meets) => places.push(to),
            None => {
                ren.fields.push((x, to));
                continue;
            }
        }
        repeated.push(p);
    }
    if !places.is_empty() {
        if places.iter().any(|&to| to >= own.depth) && stage < Stage::Last {
            return Err(word(Blocked::NonLinear));
        }
        // (beside an argument that is passed over, so is each that is a field)
        if places.iter().any(|&to| to >= own.depth) {
            let gone = ren.fields.extract_if(.., |f| f.1 >= own.depth);
            repeated.extend(gone.filter_map(|f| projected(c, f.0)));
        }
        places.sort_unstable();
        places.dedup();
        without(c, &mut ren, own, &places);
    }
    Ok(Inverse {
        ren,
        repeated,
        places,
        resting: (Vec::new(), own),
    })
}

/// The blank stands at variables, of which one is repeated.
pub fn repeats(m: &mut Machine, spine: &Spine, depth: u32) -> bool {
    let found = invert(m, spine, depth, Stage::Walk);
    found.map_or_else(
        |why| why == word(Blocked::NonLinear),
        |it| !it.repeated.is_empty(),
    )
}

/// The blank stands at distinct variables.
pub fn at_variables(m: &mut Machine, v: Val, depth: u32) -> bool {
    let spine = Spine::of(m, v).expect("a blank");
    invert(m, &spine, depth, Stage::Horizon)
        .is_ok_and(|it| it.repeated.is_empty() && it.ren.fields.is_empty())
}

fn binds(entry: Entry) -> bool {
    matches!(entry, Entry::Var | Entry::Dim | Entry::Cof)
}

/// The levels from `to` on are listed one by one.
fn lower(m: &Machine, ren: &mut Ren, own: Cx, to: u32) {
    let bound = m
        .bound_from(m.outer(own, ren.prefix.min(own.depth)), to)
        .into_iter();
    let bound = bound.filter(|&l| binds(m.entry_at(own, l)));
    ren.extra.extend(bound.map(|l| (l, l)));
    ren.prefix = ren.prefix.min(to);
}

/// Nothing goes to these places, which ascend.
fn without(m: &mut Machine, ren: &mut Ren, own: Cx, places: &[u32]) {
    lower(m, ren, own, places[0]);
    ren.extra.retain(|to| places.binary_search(&to).is_err());
    ren.fields.retain(|f| places.binary_search(&f.1).is_err());
    ren.stamp = m.stamp();
}

/// The renaming of `cx` that lacks these levels, which ascend. `named` is asked of each later variable whose type names one of them:
/// none, the levels cannot go; true, it goes too; false, it stays.
fn lacking(
    m: &mut Machine,
    cx: Cx,
    levels: &mut Vec<u32>,
    mut named: impl FnMut(&mut Machine, &mut Ren, u32) -> Option<bool>,
) -> Option<Ren> {
    let mut ren = Ren::own(cx);
    without(m, &mut ren, cx, levels);
    for l in m.bound_from(cx, levels[0] + 1) {
        let Err(at) = levels.binary_search(&l) else {
            continue;
        };
        if m.entry_at(cx, l) == Entry::Var
            && m.offends(&ren, m.type_at(cx, l), cx.depth)
            && named(m, &mut ren, l)?
        {
            levels.insert(at, l);
            without(m, &mut ren, cx, &[l]);
        }
    }
    Some(ren)
}

/// The type does not convert with itself at new variables for those of these levels.
fn rests_on(m: &mut Machine, cx: Cx, ty: Val, levels: &[u32]) -> bool {
    let new = |(&l, to): (&u32, u32)| [l, to].map(|l| m.var(l as usize, Val::NONE)).into();
    let by = Vec::from_iter(levels.iter().zip(cx.depth..).map(new));
    let copy = m.replaced(ty, &by);
    !m.by_spelling(|m| m.conv_ty(cx.depth as usize + by.len(), ty, copy))
}

/// Drops these levels from an open blank, if its type allows; last of all, as it reads with calls opened.
pub fn prune(el: &mut El, id: BlankId, levels: Vec<u32>) -> bool {
    let began = el.m.meter.steps();
    let pruned = cut(el, id, levels);
    el.did(Doing::Cutting, Some(id), began, None);
    pruned
}

fn cut(el: &mut El, id: BlankId, mut levels: Vec<u32>) -> bool {
    let (cx, ty, last) = (el.m.row(id).cx, el.m.row(id).ty, el.stage() >= Stage::Last);
    levels.retain(|&l| l < cx.depth && el.m.entry_at(cx, l) != Entry::Dead);
    if levels.is_empty() {
        return true;
    }
    let opened = |m: &mut Machine, ren: &mut Ren, v| {
        (ren.opens, ren.opens_all, ren.stamp) = (last, last, m.stamp());
        *m.openings() = u32::MAX;
        m.read(ren, v).ok()
    };
    let kept = |m: &mut Machine, ren: &mut Ren, l| opened(m, ren, m.type_at(cx, l)).map(|_| false);
    let Some(mut ren) = lacking(el.m, cx, &mut levels, kept) else {
        return false;
    };
    if el.m.offends(&ren, ty, cx.depth) {
        let Some(read) = opened(el.m, &mut ren, ty) else {
            return false;
        };
        el.m.retype(id, At { tm: read, cx });
    }
    el.m.prune(id, &levels);
    true
}

/// The places of repeated variables go, if the blank's type allows; last of all, with what rests on them.
fn unrepeated(c: &mut C, id: BlankId, inverse: &mut Inverse) -> Option<()> {
    let (own, last) = (c.row(id).cx, c.host.stage() >= Stage::Last);
    let (cx, ty) = extended(c, id, (inverse.ren.dst - own.depth) as usize)?;
    let mut resting = Vec::new();
    let ren = lacking(c, cx, &mut inverse.places, |m, ren, l| {
        let named = m.read(ren, m.type_at(cx, l)).is_err();
        resting.extend(named.then_some(l));
        (last || !named).then_some(named)
    })?;
    (c.read(&ren, ty).is_ok() || last && !rests_on(c, cx, ty, &inverse.places)).then_some(())?;
    let gone = (inverse.ren.extra.sorted().into_iter()).filter(|it| resting.contains(&it.1));
    inverse.resting = (gone.collect(), cx);
    (inverse.repeated).extend(inverse.resting.0.iter().map(|it| it.0));
    without(c, &mut inverse.ren, own, &inverse.places);
    Some(())
}

/// The variable that offends has lost its place for its type, which rests on nothing that goes.
fn gets_its_place(c: &mut C, inverse: &mut Inverse, stop: Stop) -> bool {
    let x = c.path(stop).last().expect("it");
    let (View::Var(l), cx) = (c.view(x), inverse.resting.1) else {
        return false;
    };
    let Some(k) = inverse.resting.0.iter().position(|it| it.0 == l) else {
        return false;
    };
    let (to, mut others) = (inverse.resting.0.swap_remove(k).1, inverse.places.clone());
    others.retain(|&it| it != to);
    let ty = c.type_at(cx, to);
    !rests_on(c, cx, ty, &others) && {
        inverse.repeated.retain(|&it| it != l);
        c.send(&mut inverse.ren, x, to);
        (inverse.places, inverse.ren.stamp) = (others, c.stamp());
        true
    }
}

/// `prune` of all levels from this one on.
fn prune_from(el: &mut El, id: BlankId, level: u32) -> bool {
    let (cx, ty, last) = (el.m.row(id).cx, el.m.row(id).ty, el.stage() >= Stage::Last);
    let mut ren = Ren::own(cx);
    (ren.prefix, ren.opens, ren.opens_all, ren.stamp) = (level, last, last, el.m.stamp());
    if level >= cx.depth {
        return true;
    }
    if el.m.offends(&ren, ty, cx.depth) {
        *el.m.openings() = u32::MAX;
        let Ok(read) = el.m.read(&ren, ty) else {
            return false;
        };
        el.m.retype(id, At { tm: read, cx });
    }
    el.m.prune_from(id, level);
    true
}

/// Two values of one blank, at variables: it cannot read the places at which they differ.
pub fn intersect(c: &mut C, j: Judgment) -> bool {
    let (id, depth) = (BlankId(c.aux(j.a)), j.cx.depth);
    let (own, [x, y]) = (c.row(id).cx, [j.a, j.b].map(|v| c.place_of(v).list));
    let from = c.count(c.common(x, y));
    let both = c
        .entries_from(x, from)
        .into_iter()
        .zip(c.entries_from(y, from));
    let mut apart = Vec::new();
    if !at_variables(c, j.a, depth) || !at_variables(c, j.b, depth) {
        return false;
    }
    for ((p, q), l) in both.zip(from..own.depth) {
        let (entry, [p, q]) = (
            c.entry_at(own, l),
            [p, q].map(|v| as_an_entry(c, v, Stage::Horizon)),
        );
        match entry {
            _ if p == q => {}
            Entry::Var if p.tag() != Tag::Var || q.tag() != Tag::Var => return false,
            Entry::Var if c.aux(p) != c.aux(q) => apart.push(l),
            Entry::Var if c.binder_of(p) != c.binder_of(q) => return false,
            Entry::Dim | Entry::Cof if p != q => return false,
            _ => {}
        }
    }
    let read = (c.type_of_pair(j)).is_none_or(|ty| c.is_read(depth, ty) == conv::Reads::Yes);
    let pruned = read && !apart.is_empty() && prune(c.host, id, apart);
    if pruned {
        c.host.note_narrowed(id, None);
    }
    pruned
}

/// The context of the blank with a variable for each argument, and the type there.
pub fn extended(m: &mut Machine, id: BlankId, mut args: usize) -> Option<(Cx, Val)> {
    let (mut cx, mut ty) = (m.row(id).cx, m.row(id).ty);
    while args > 0 {
        ty = m.force(ty);
        match m.view(ty) {
            View::Pi(..) => {
                let (dom, x);
                dom = m.pi_dom(ty);
                (cx, x) = m.assume(cx, dom);
                (ty, args) = (m.pi_cod(ty, x), args - 1);
            }
            View::Ext(n, ..) => {
                let dims = Vec::from_iter((cx.depth..cx.depth + n).map(Val::dim));
                (0..n).for_each(|_| cx = m.assume(cx, Val::INTERVAL).0);
                let dims = m.run_of(&dims);
                (ty, args) = (m.family(ty, dims), args.checked_sub(n as usize)?);
            }
            _ => return None,
        }
    }
    Some((cx, ty))
}

/// `spine ≡ other`, of which the first is as the comparison met it.
pub fn solve(c: &mut C, j: Judgment, spine: &Spine, both: [Val; 2]) -> Tried {
    let (began, mut found) = (c.meter.steps(), None);
    let tried = solve_by_reading(c, j, spine, both, &mut found);
    (c.host).did(Doing::ReadingBack, Some(spine.id), began, found);
    tried
}

fn solve_by_reading(
    c: &mut C,
    j: Judgment,
    spine: &Spine,
    both: [Val; 2],
    made: &mut Option<Tm>,
) -> Tried {
    let [met, now] = both.map(|v| c.host.as_a_solution(v));
    if now != both[1] && c.blocker(now).is_some() {
        return Tried::Said(Said::Again(spine.applied(), now));
    }
    let (id, flex, depth) = (spine.id, spine.applied(), j.cx.depth);
    let stage = c.host.stage();
    c.forget_renamings();
    let mut inverse = match invert(c, spine, depth, stage) {
        Ok(it) => it,
        Err(why) => return one_element(c, j, spine).unwrap_or(Tried::Waits(why)),
    };
    if !inverse.places.is_empty() && unrepeated(c, id, &mut inverse).is_none() {
        return waits(Blocked::PruningTypeIllFormed);
    }
    if let Some(tried) = on_its_faces(c, j, spine, now) {
        return tried;
    }
    let ty = c.type_of(flex);
    c.guards_met();
    let ends = c.ends_read();
    let (mut again, since) = (false, c.meter.steps());
    let folded = [met, now]
        .into_iter()
        .find_map(|v| Some((v, c.read_at(&inverse.ren, v, ty, depth).ok()?)));
    let (mut other, mut term) = match folded {
        Some((v, t)) => (v, t),
        None => match opened(c, j, spine, &mut inverse, now, &mut again) {
            Ok(t) => (Val::NONE, t),
            Err(tried) => return tried,
        },
    };
    let mut guards = c.guards_met();
    while !guards.is_empty() {
        // (what was found out of the way stays so)
        let mut seen = Default::default();
        guards.retain(|&g| {
            let is = in_the_way(c.host, g, id, &mut seen);
            is.then(|| seen = Default::default()).is_some()
        });
        if let Some(&g) = guards.first() {
            // (what is being run may let it through before anything has to be opened)
            let under_way = guards.iter().any(|&g| c.host.waits_for(g).is_none());
            let ren = &mut inverse.ren;
            ren.bars.as_mut().expect("bars").append(&mut guards);
            let opened = (j.cx.late || !under_way).then(|| opening(c, j, ren, [now, ty]));
            let Some(Ok(t)) = opened.flatten() else {
                c.note(conv::On::Blank(g));
                return waits(Blocked::TermWaits);
            };
            (other, term, guards) = (Val::NONE, t, c.guards_met());
        }
    }
    // (where faces may come to hold, a blank is what its type says there)
    let cube = |&(x, _): &(Val, bool)| matches!(c.view(x), View::Dim(_) | View::CofVar(_));
    if c.cube_levels(c.row(id).cx).next().is_some() || arguments(c, spine).iter().any(cube) {
        let (mut todo, mut seen) = (Vec::new(), Set::default());
        c.open_blanks_of(term, &mut todo);
        while let Some(b) = todo.pop() {
            let named = if seen.insert(b) {
                named_on_its_faces(c, b)
            } else {
                Vec::new()
            };
            if named.contains(&id) {
                c.note(conv::On::Blank(b));
                return waits(Blocked::Occurs);
            }
            todo.extend(named);
        }
    }
    let (ty, mut owed, levels) = (c.force(ty), None, c.open_blanks()[1] > 0);
    if (levels || j.types())
