// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the core has found, in words: its contexts, blanks and terms are made again here, and shown.

mod hovers;
mod matches;
mod said;
pub(crate) mod tactics;
mod words;

pub(crate) use words::plainly;

use super::cubical::Branches;
use super::determined::How;
use super::error::{ElabError, ElabErrorKind as EK};
use super::meta::{self, BlockReason, Origin};
use super::unify::{self, UnifyError};
use super::{Cx, Elab, FaceIs, PFace, termmap};
use crate::ast::{Ast, GlobalId, ImplicitBinder, TmRef};
use crate::elab::shows::kcx::*;
use crate::hash::Map;
use crate::matter::NamedItem;
use crate::report::{Note, NoteKind};
use crate::scope::ScopedKind;
use crate::span::Span;
use crate::token::TokIx;
use crate::trees::lower::Back;
use antt_terms::level::{Level, LevelParam};
use antt_terms::syntax::{DefId, Ix, MetaId, Name, Tm, TmId};
use antt_text::copy::Referent;
use antt_text::door::FIRST_BLANK;
use antt_text::refusal::Refusal;
use antt_tree::finding::parts::{SidesThatWaited, Solvers, Sortless};
use antt_tree::finding::{
    Blank, BlankOrigin, BlankTold, Blocked, Context, Finding, Held, Holds, KernelRejected,
    LevelOrigin, Mark, Matter, Meta, Shown, ShownLevel, Step, Sym, Thing, Why, of_match,
};
use antt_tree::made::{Dead, Hole, HoleIs, Made};
use antt_tree::syntax::{DeclId, DeclKind, Var};
use antt_tree::{Place, Tree};
use std::rc::Rc;

/// A context of the core's as one of ours, which may have more entries.
#[derive(Clone)]
struct Here {
    cx: Cx,
    /// the level here of each of them
    levels: crate::pvec::PVec<u32>,
    /// the levels here of those that are no `let`s
    variables: crate::pvec::PVec<u32>,
    helpers: super::lift::WhereFns,
    functions: Vec<super::OpaqueFn>,
    /// those of the `unfolding` line, in a body
    symbols: super::LineSymbols,
    in_a_form: bool,
    /// in the header of the block of this number
    header: Option<usize>,
    /// The level here of a cofibration variable that is assumed, for which the core's terms have ⊤; and whether ⊤ may stand for something else too.
    holds: (Option<u32>, bool),
    /// the levels here of the `let`s that are a blank under λs, each with that blank
    functions_of_blanks: crate::pvec::PVec<(u32, Rc<OpenAt>)>,
}

/// A metavariable at the variables of these levels.
type OpenAt = (MetaId, Vec<u32>);

impl Here {
    /// The core's level of one of ours.
    fn theirs(&self, ours: u32) -> Option<u32> {
        let (mut from, mut to) = (0, self.levels.len());
        while from < to {
            let half = (from + to) / 2;
            match self.levels[half] < ours {
                true => from = half + 1,
                false => to = half,
            }
        }
        (self.levels.get(from) == Some(&ours)).then_some(from as u32)
    }
}

/// A blank's metavariable; for each of its arguments the core's level (none for a proof), and what stands for it where the core
/// has nothing; and the depth of the blank's context in the core.
type Remade = (MetaId, Rc<[(Option<u32>, TmId)]>, u32);

pub(crate) struct Teller<'t, 'a, 'g, 'v> {
    pub el: &'t mut Elab<'a>,
    pub st: &'t mut Reader<'g, 'v>,
    pub made: &'t Made,
    pub tree: &'t Tree,
    pub back: &'t Back<'a>,
    said: &'t [Refusal],
    root: Here,
    under_the_line: Option<(Cx, super::LineSymbols)>,
    /// by block: [`crate::scope::OpenedHere::above`]
    above: Map<usize, Option<std::sync::Arc<[crate::scope::OpenedHere]>>>,
    nodes: Vec<Option<TmId>>,
    /// by the last step, and the number of the list of levels below it that are not read
    contexts: Map<(u32, u32), Here>,
    /// such lists, each by its front and its last; the empty one is 0
    unread: Map<(u32, u32), u32>,
    /// of each step: how many entries there are after it, and the leaf in which it stands
    depths: Vec<(u32, Context)>,
    served_at: crate::hash::Set<(u32, u32)>,
    /// the calls that are still to be noted where these levels are not read
    to_serve: Vec<([Shown; 2], Rc<[u32]>)>,
    holes: Map<u32, &'t Hole>,
    metas: Map<u32, Remade>,
    /// the blanks whose contexts are being made
    under_way: Vec<u32>,
    /// how many origins are being looked up, and the solutions that wait for that to end
    origins: u32,
    to_solve: Vec<(Here, Blank, Shown)>,
    names: Map<u32, &'t str>,
    placed: Map<(u32, u32), usize>,
    /// the applications by the places of their beginnings; the written motives; the level blank of each blank's universe
    beginnings: Map<Place, antt_tree::syntax::TmId>,
    motives: crate::hash::Set<antt_tree::syntax::TmId>,
    universes: Map<Blank, u32>,
    put: termmap::NodeMemo,
    /// the steps that bind a name of a pattern to what a match has made of it
    decided: crate::hash::Set<u32>,
    /// the metavariable for each definition that is a `where` function
    helpers: Map<u32, MetaId>,
    instead: Map<u32, TmId>,
    /// a context under so many more binders; each comparison binds variables of its own, so its sides are part of the key
    beneath: Map<(Context, u32, Option<[Shown; 3]>), Here>,
    sides: Map<Shown, [Shown; 3]>,
    /// the text whose rule made the refusal in hand: several nodes can have one place
    in_hand: Option<antt_tree::syntax::TmId>,
    /// the context at each hole, and at a refusal
    at_holes: Vec<(Span, Cx)>,
    /// the entries of the contexts of the goals so far
    lines_of_goals: usize,
    /// a term named something that is not at hand, so what was made of it is not to be shown
    pub lacks: bool,
}

/// Past this many entries in the goals' contexts, a hole that has a goal is not shown again.
const MOST_LINES: usize = 1 << 16;

/// How many terms are computed after the task for the words of several refusals.
const MOST_JOBS: usize = 64;

/// What runs from or to a host's ticket is told where it begins.
pub(crate) fn span(Place { start, end }: Place) -> Span {
    let a_ticket = matches!(
        Span::at(end as usize).placed(),
        crate::span::Placed::Ticket(_)
    );
    let a_range = start <= end && !a_ticket;
    Span {
        start,
        end: if a_range { end } else { start },
    }
}

/// Fills `el` with the goals, notes and hovers of `made`; gives its refusal, or what it left open.
pub(crate) fn tell<'a>(
    el: &mut Elab<'a>,
    root: &Cx,
    st: &mut Reader<'_, '_>,
    globals: &antt_terms::Globals,
    (made, tree, back, said): (&Made, &Tree, &Back<'a>, &[Refusal]),
) -> Result<Vec<meta::Unsolved>, ElabError> {
    let mut t = Teller::new(el, root, st, globals, (made, tree, back, said));
    // (a look-up brings what no text names)
    if let Some(named) = t.el.named_bare.as_mut().map(std::sync::Arc::make_mut) {
        let all = Vec::from_iter(t.nodes.iter().copied().flatten());
        globals.terms().for_each_reachable(&all, |_, it| {
            named.2.extend(if let Tm::Def(d, _) = it {
                Some(d)
            } else {
                None
            })
        });
        named.2.sort_unstable();
        named.2.dedup();
    }
    let inserted = |step: &Step<u32>| match *step {
        Step::Bind { var, inserted, .. } => {
            inserted || var.is_some_and(|x| tree[x].origin == antt_tree::syntax::Origin::Inserted)
        }
        _ => false,
    };
    t.el.look_ups.a_binder_was_inserted = made.told.steps.iter().any(|it| inserted(&it.1));
    let refused = (made.stop.iter()).flat_map(|first| std::iter::once(first).chain(&first.also));
    t.el.look_ups.stopped_in_a_copy = (refused.flat_map(|it| &it.asides))
        .any(|it| matches!(it, antt_tree::finding::Aside::InACopy(_)));
    (made.told.waiting.iter()).for_each(|it| t.one_comparison(&it.sides));
    t.what_the_text_mentions();
    t.clauses_and_cases();
    for (k, (_, step)) in (0..).zip(&made.told.steps) {
        if let Step::Mark(Mark::Helper { .. }) = step {
            t.here(Some(k));
        }
    }
    made.told.served.iter().for_each(|it| t.served(*it, &[]));
    // (what the text leaves out goes by its place, parts last; holes and terms that wait come as they were met)
    let owed = Vec::from_iter((0..).zip(&made.told.blanks).filter(|it| it.1.owed));
    let rank = |it: &BlankTold| match it.origin {
        BlankOrigin::Hole | BlankOrigin::StandIn | BlankOrigin::Called { .. } => None,
        BlankOrigin::Component { .. } | BlankOrigin::Refined { .. } => Some((true, it.at.start)),
        _ => Some((false, it.at.start)),
    };
    let mut left_out = Vec::from_iter(owed.iter().filter_map(|it| Some((rank(it.1)?, it.0))));
    left_out.sort_unstable_by(|a, b| b.cmp(a));
    for (b, it) in owed {
        t.meta(Blank(
            rank(it).and_then(|_| left_out.pop()).map_or(b, |it| it.1),
        ));
    }
    for (e, ahead) in &made.told.ahead {
        let (arena, node) = back.nodes[e.ix()];
        let around = t.el.in_arena(t.arena(arena));
        let ahead = ahead.iter().map(|it| it.map(|it| t.binder(it))).collect();
        t.el.ahead_of_an_elim.insert(t.el.node_key(node), ahead);
        t.el.back_to(around);
    }
    for &(k, from) in &made.told.refined_levels {
        let (p, from) = (t.level_meta(k), t.meta(from));
        let what = t.el.describes(&t.el.metas.entry(from).origin);
        t.el.metas.level_is_of_a_refined(p, from, &what);
    }
    for &(b, on_behalf) in &made.told.narrowed {
        let both = (t.meta(b), on_behalf.map(|it| t.meta(it)));
        t.el.narrowed_as_told.push(both);
    }
    t.unreachable_holes();
    t.notes();
    t.solved_late();
    for it in &made.own_work {
        let whose = it.whose.as_ref().map(|(at, origin, binder)| {
            t.names
                .extend(binder.iter().map(|(x, name)| (x.0, &**name)));
            t.origin(*at, *origin)
                .reported_under(&Default::default(), None)
        });
        t.el.worked_for.push(whose);
    }
    t.large_solutions();
    if let (None, n @ 1..) = (&made.stop, made.carried.1) {
        let said = format!(
            "antt skipped a check of its own work on {n} clause(s) or case(s) here: it could not read the right side a second time, and compared each with what it first read. The kernel still checks the term"
        );
        t.el.notes.push(Note::new(
            span(tree[tree.root()].name.at),
            NoteKind::CasesNotChecked,
            said,
        ));
    }
    t.cases_of_calls();
    t.hovers();
    t.fillings();
    let mut unlisted = crate::hash::Set::new();
    for it in &made.told.waiting {
        let reason = if it.chosen {
            BlockReason::Chosen
        } else {
            t.block_reason(it.why)
        };
        let problem = t.problem(&it.sides);
        // (of the holes that it waits for, those in its own text)
        let inside = |on: &Meta| match *on {
            Meta::Blank(b) => {
                (t.holes.get(&b.0)).is_some_and(|h| span(it.at).covers(span(h.place)))
            }
            Meta::Level(_) => false,
        };
        let a_hole = |on: &Meta| matches!(on, Meta::Blank(b) if t.holes.contains_key(&b.0));
        let some = it.on.iter().any(inside);
        // (and one at a hole's very place waits for no term beside it)
        let here = |on: &Meta| matches!(on, Meta::Blank(b) if t.holes.get(&b.0).is_some_and(|h| h.place == it.at));
        let alone = it.on.iter().any(here);
        let stands = |on: &Meta| matches!(on, Meta::Blank(b) if made.told.blanks[b.0 as usize].origin == BlankOrigin::StandIn);
        // (a blank that meets a hole waits with it)
        let met = it.why == Blocked::Hole && it.on.iter().any(a_hole);
        let mut on = it.on.clone();
        // (the head, which is listed behind its arguments, is what is to be written)
        if it.why == Blocked::NotAPattern && !on.is_empty() {
            on.rotate_right(1);
        }
        on.retain(|on| (!some || inside(on) || !a_hole(on)) && !(alone && stands(on)));
        on.retain(|on| !met || a_hole(on) || stands(on));
        let kind = if it.of_a_boundary {
            EK::BoundaryMismatch
        } else {
            EK::TypeMismatch
        };
        let id = t.post(problem, it.at, (kind, None), (&on, reason));
        t.binds_its_own(id, &it.sides);
        for on in &it.demanded {
            if let Meta::Blank(b) = *on {
                let m = t.meta(b);
                t.el.metas.constraints[id.0 as usize].demanded.push(m);
            }
        }
        let waits_inside = |on: &Meta| match *on {
            Meta::Blank(b) => {
                let its = &made.told.blanks[b.0 as usize];
                its.origin == BlankOrigin::StandIn && span(it.at).covers(span(its.at))
            }
            Meta::Level(_) => false,
        };
        let some = some || it.on.iter().any(waits_inside);
        let by =
            (it.by).filter(|by| some && it.guards.is_none() && *by != it.at && t.has_faces(*by));
        if let Some(by) = by {
            let (cx, ty) = (t.root(), t.any_type());
            let origin = t.stand_in(span(by));
            let (m, nothing) = t.el.metas.fresh(&cx, t.st, ty, origin);
            t.el.metas.is_guarded_by(m, id, nothing);
            unlisted.insert(t.el.metas.shown(m));
        }
        if let Some(stand_in) = it.guards {
            let behind = made.told.blanks[stand_in.0 as usize].behind;
            let nothing = t.el.terms().add(Tm::Prf);
            let (stand_in, behind) = (t.meta(stand_in), behind.map_or(nothing, |it| t.tm(it)));
            // (a type that the term states holds its neighbors' values at its faces)
            let ts = t.el.terms();
            let mut bare = |_: &mut Reader<'_, '_>, _, it| match ts.get(it) {
                Tm::The(_, term) => Some(term),
                _ => None,
            };
            let behind = termmap::map_nodes_of_a_graph(ts, t.st, behind, false, &mut bare);
            t.el.metas.is_guarded_by(stand_in, id, behind);
        }
    }
    let listed: crate::hash::Set<_> = made.unsolved.iter().map(|it| it.open).collect();
    // (a hover makes levels of its own)
    let of_hovers = |k: &u32| !made.hovers.is_empty() && !listed.contains(&Meta::Level(*k));
    unlisted.extend(
        (0..made.told.level_blanks.len() as u32)
            .filter(of_hovers)
            .map(|k| format!("?ℓ{k}")),
    );
    let guarded: crate::hash::Set<_> = made
        .told
        .waiting
        .iter()
        .filter_map(|it| it.guards)
        .collect();
    for (b, it) in (0..)
        .map(Blank)
        .zip(&made.told.blanks)
        .filter(|it| it.1.owed)
    {
        if let (BlankOrigin::StandIn | BlankOrigin::Called { .. }, Some(ty)) = (it.origin, it.ty) {
            let listed = listed.contains(&Meta::Blank(b));
            let stand_in = t.meta(b);
            unlisted.extend((!listed).then(|| t.el.metas.shown(stand_in)));
            if let (false, Some(on)) = (guarded.contains(&b), it.waits_for) {
                t.a_check_waits(stand_in, (ty, it.at), on);
            }
            if it.failed {
                t.el.metas.has_failed(stand_in);
            }
        }
    }
    let all = (made.stop.iter()).flat_map(|first| std::iter::once(first).chain(&first.also));
    let several = made.stop.as_ref().is_some_and(|it| !it.also.is_empty());
    let (mut told, mut jobs, mut waited) = (Vec::new(), Vec::new(), Vec::new());
    for it in all {
        let Some(no) = t.refusal(it) else {
            waited.extend(it.is_late().then_some(it));
            continue;
        };
        if several && jobs.len() < MOST_JOBS {
            let mut its = t.el.jobs_for_the_words_of(&no);
            if !told.is_empty() {
                super::NfSide::are_of_later_refusals(&mut its, &jobs);
            }
            jobs.extend(its);
        }
        told.push(no);
    }
    if let Some(first) = told.first_mut() {
        t.one_of_these_fails(first);
    }
    told.iter().for_each(|it| t.left_as_expected(it));
    let mut shown = None;
    made.stop.each(&mut |it| {
        if let Held::Shown(it) = it
            && (it.0 as usize) < made.told.shown.len()
        {
            shown.get_or_insert(it);
        }
    });
    if let Some((no, shown)) = told.first().zip(shown) {
        let cx = t.cx(shown);
        t.at_holes.push((no.span, cx));
    }
    t.elims_at_terms(told.first());
    let mut end = t.root.clone();
    end.symbols = (t.under_the_line.clone()).map_or(end.symbols, |it| it.1);
    t.stands_in(&end);
    t.el.amb.opaque_fns.clear();
    let mut theirs = meta::OfHoles::default();
    for &(it, hole) in &made.told.of_holes {
        let hole = span(made.told.blanks[hole.0 as usize].at);
        match it {
            Meta::Blank(b) => theirs.metas.insert(t.meta(b), hole),
            Meta::Level(k) => theirs.levels.insert(k as usize, hole),
        };
    }
    t.el.of_holes_as_told = theirs;
    if t.el.metas.tells_what_fits && !made.told.fits.is_empty() {
        let guessed = t.guessed();
        return t.el.tell_at_the_horizon(root, t.st, guessed);
    }
    let late = !t.el.woken_failures.is_empty();
    // (a comparison of the body has waited under the `unfolding` line)
    let in_the_body = |cx: &Cx| {
        let mut failed = t.el.woken_failures.iter();
        failed.any(|it| t.el.metas.constraint(it.0).cx.assumes_as(&cx.k))
    };
    let end = (t.under_the_line.clone())
        .map(|it| it.0)
        .filter(in_the_body);
    let open = match told.is_empty() || late {
        true => {
            t.el.tell_at_the_horizon(end.as_ref().unwrap_or(root), t.st, Vec::new())
        }
        false => Ok(Vec::new()),
    };
    let leads = (made.stop.as_ref()).is_some_and(Finding::is_late);
    if several {
        match leads {
            true => super::NfSide::are_of_later_refusals(&mut jobs, &t.el.side_jobs),
            false => t.el.side_jobs.clear(),
        }
        t.el.side_jobs.extend(jobs);
    }
    match open {
        Ok(mut open) if told.is_empty() => {
            open.retain(|it| !unlisted.contains(&it.id));
            return Ok(open);
        }
        Ok(_) => {
            let at = if leads { 0 } else { told.len() };
            told.splice(
                at..at,
                waited
                    .into_iter()
                    .map(|it| plainly(it, "; its terms cannot be shown")),
            );
        }
        Err(late) => {
            for (k, failure) in late.with_the_others().into_iter().enumerate() {
                let before = told.iter().rposition(|e| e.span.end <= failure.span.start);
                let at = before.map_or(usize::from(!leads || k > 0), |it| it + 1);
                told.insert(
                    if leads && k == 0 {
                        0
                    } else {
                        at.min(told.len())
                    },
                    failure,
                );
            }
        }
    }
    t.advise(&mut told);
    let first = told.remove(0);
    Err(first.and_also(told))
}

impl<'t, 'a, 'g, 'v> Teller<'t, 'a, 'g, 'v> {
    fn new(
        el: &'t mut Elab<'a>,
        root: &Cx,
        st: &'t mut Reader<'g, 'v>,
        globals: &antt_terms::Globals,
        (made, tree, back, said): (&'t Made, &'t Tree, &'t Back<'a>, &'t [Refusal]),
    ) -> Self {
        let told = &made.told;
        let first = el.level_names.len() as u32;
        let param = |k| first + k;
        st.levels_are_open_from(first);
        let nodes = antt_text::door::open_nodes(globals, &made.shown, &param).unwrap_or_default();
        let by_blank = |hole: &'t Hole| match hole.is {
            HoleIs::Goal { blank, .. } => Some((blank.0, hole)),
            HoleIs::Unreachable(_) => None,
        };
        let at = |k| tree.at(antt_tree::syntax::TmId::new(k));
        let (mut beginnings, mut motives) = (Map::default(), crate::hash::Set::new());
        for e in (0..tree.tms()).map(antt_tree::syntax::TmId::new) {
            match tree[e] {
                antt_tree::syntax::Tm::App(_, args) => {
                    beginnings.extend(tree[args].iter().map(|it| (it.upto, e)))
                }
                antt_tree::syntax::Tm::Elim { motives: its, .. } => {
                    motives.extend(tree[its].iter().copied())
                }
                _ => {}
            }
        }
        let universe = |(k, it): (u32, &(Place, LevelOrigin, bool))| match it.1 {
            LevelOrigin::UniverseOf(b) => Some((b, k)),
            _ => None,
        };
        let mut t = Teller {
            root: Here {
                cx: root.clone(),
                levels: Default::default(),
                variables: Default::default(),
                helpers: Default::default(),
                functions: Vec::new(),
                symbols: Default::default(),
                in_a_form: false,
                header: None,
                holds: (None, holds_otherwise(tree)),
                functions_of_blanks: Default::default(),
            },
            under_the_line: None,
            above: Map::default(),
            nodes,
            contexts: Map::default(),
            unread: Map::default(),
            depths: depths_and_leaves(&told.steps),
            served_at: Default::default(),
            to_serve: Vec::new(),
            holes: made.holes.iter().filter_map(by_blank).collect(),
            metas: Map::default(),
            under_way: Vec::new(),
            origins: 0,
            to_solve: Vec::new(),
            names: told.names.iter().map(|(n, it)| (n.0, &**it)).collect(),
            beginnings,
            motives,
            universes: (0..).zip(&told.level_blanks).filter_map(universe).collect(),
            placed: (0..tree.tms())
                .map(|k| ((at(k).start, at(k).end), k))
                .collect(),
            put: Default::default(),
            decided: decided_by_matches(&told.steps),
            helpers: Map::default(),
            instead: Map::default(),
            beneath: Map::default(),
            sides: Map::default(),
            in_hand: None,
            at_holes: Vec::new(),
            lines_of_goals: Default::default(),
            lacks: false,
            el,
            st,
            made,
            tree,
            back,
            said,
        };
        for &(at, origin, _) in &told.level_blanks {
            let origin = t.level_origin(at, origin);
            t.el.metas.fresh_level(origin);
        }
        let open =
            |l: &antt_tree::ids::Level| l.params.iter().any(|it| it.0 >= antt_values::FIRST_BLANK);
        for (at, all) in told.level_lists.iter().filter(|it| it.1.iter().any(open)) {
            let all = all.iter().map(|it| t.level_of(it)).collect();
            t.el.metas.level_lists.insert(span(*at), all);
        }
        let mut solved = told.solved_levels.iter().peekable();
        for (k, _) in (0..).zip(&told.level_blanks).filter(|it| !it.1.2) {
            let to = solved.next_if(|it| it.0 == k);
            let to = to.map_or(Level::constant(0), |it| t.level_of(&it.1));
            (t.el.metas).solve_level(LevelParam(first + k), to);
        }
        t
    }

    /// The two sides that a stop was comparing, if they were handed over.
    fn compared_at(&self, stop: &antt_tree::finding::Stopped) -> Option<(Shown, Shown)> {
        let all = self.made.told.shown.len();
        (stop.comparing).filter(|it| (it.0.0.max(it.1.0) as usize) < all)
    }

    /// After the kernel's no: the comparisons that were left to it and are too long to make again.
    fn one_of_these_fails(&mut self, refusal: &mut ElabError) {
        use KernelRejected::{ElaborationMetALimit, RefusedByTheKernel};
        let Some(no) = self.made.stop.as_ref() else {
            return;
        };
        if !matches!(&no.matter, Matter::KernelRejected(RefusedByTheKernel { refused }) if refused.limit.is_none())
        {
            return;
        }
        let long = no.also.iter().skip(1).filter_map(|it| match &it.matter {
            Matter::KernelRejected(ElaborationMetALimit { stopped, .. }) => {
                Some((it.at, self.compared_at(stopped)?))
            }
            _ => None,
        });
        let (long, lines) = (Vec::from_iter(long), self.el.toks.lines(self.el.src));
        for (k, &(at, (expected, found))) in long.iter().enumerate() {
            let (cx, expected, found) = (self.cx(expected), self.val(expected), self.val(found));
            let [(expected, _), (found, _)] =
                (self.el).show_two_vals_metas_capped(&cx, self.st, None, &expected, &found);
            let before = match (k, long.len()) {
                (0, 1) => {
                    ". This comparison may be the one that does not hold; it takes too long to make again: at "
                }
                (0, _) => {
                    ". One of these comparisons may not hold; they take too long to make again: at "
                }
                _ => "; at ",
            };
            let at = crate::message::Place::range(self.el.src, &lines, span(at));
            refusal.message.append(crate::m![
                before,
                at,
                ", `",
                &found.plain(),
                "` against `",
                &expected.plain(),
                "`"
            ]);
        }
    }

    /// None: it is told at the horizon, with the other comparisons that waited.
    fn refusal(&mut self, it: &Finding) -> Option<ElabError> {
        (self.lacks, self.in_hand) = (false, it.text);
        if let Some(text) = it.text {
            self.el.in_arena(self.arena(self.back.nodes[text.ix()].0));
        }
        let placed = self.node(it.at).is_some() || it.text.is_some();
        for &b in &it.decided {
            let (m, by) = (self.meta(b), self.made.told.blanks[b.0 as usize].solved_at);
            (by.into_iter()).for_each(|by| self.el.metas.note_solved_at(m, span(by)));
            self.el.decided_as_told.push((span(it.at), m));
        }
        self.arrive_at(it.at);
        let mut told = match &it.matter {
            // (the session words it, from what is left here)
            Matter::KernelRejected(KernelRejected::ElaborationMetALimit { stopped, .. }) => {
                if let Some(doing) = stopped.doing.and_then(|it| self.doing(it)) {
                    let doing = std::rc::Rc::new(tactics::Doing(doing));
                    self.el
                        .deciding_from_here_on(|| super::Deciding::Tactic(doing));
                }
                let both = self.compared_at(stopped);
                if let (Some((expected, actual)), Some(sink)) = (both, self.el.comparing.clone()) {
                    let (cx, expected, actual) =
                        (self.cx(expected), self.val(expected), self.val(actual));
                    let [(expected, mut metas), (actual, more)] =
                        (self.el).show_two_vals_metas(&cx, self.st, &expected, &actual);
                    metas.extend(more);
                    let shown = super::ShownComparison {
                        expected: expected.plain(),
                        actual: actual.plain(),
                        legend: self.el.whose(&metas),
                    };
                    let again = stopped.again.map(span);
                    if (stopped.with_blanks || again.is_some()) && !self.lacks {
                        let (own, expected) = (shown.actual.clone(), shown.expected.clone());
                        sink.by_then.replace(Some((own, expected, again)));
                    }
                    sink.shown.replace((!self.lacks).then_some(shown));
                    if let Some((one, other, given)) = stopped.computing {
                        let (cx, one, other) = (self.cx(one), self.val(one), self.val(other));
                        let both =
                            (self.el).show_two_vals_metas_capped(&cx, self.st, None, &one, &other);
                        use crate::message::Part::Term;
                        if let [(Term(a), _), (Term(b), _)] = &both
                            && !std::mem::take(&mut self.lacks)
                        {
                            sink.failed.replace(Some(crate::elab::FailedAttempt {
                                calls: [a, b].map(|it| (**it).clone()),
                                again,
                                given,
                            }));
                        }
                    }
                }
                let leads = self.made.stop.as_ref() == Some(it);
                let stands_in = ElabError::new(EK::CannotInfer, span(it.at), "");
                return leads.then(|| self.guessing_at_the_stop(stopped.doing, stands_in));
            }
            Matter::OfAMatch {
                whole: Some(whole),
                code,
                ..
            } => {
                let mut told = self.of_a_match(&whole.0, None);
                if *code != of_match::code_and_kind(&whole.0.case.taken.why).0 {
                    told = self.left_to_a_tactic(told);
                }
                said::hinted(self, it, told)
            }
            Matter::ByATactic { answer, .. } => {
                let told = self.by_a_tactic(*answer, it.open);
                self.lacks = false;
                said::hinted(self, it, told)
            }
            _ => match words::worded(self, it) {
                // (no text says whose it is: its place does)
                Some(told) if !placed => ElabError { arena: 0, ..told },
                Some(told) => told,
                None if self.lacks => {
                    self.el.woken_failures.pop();
                    plainly(it, "")
                }
                None => return None,
            },
        };
        // (the kind is the core's: a host may give several texts one place, and the words may have found another)
        // (words that blame antt go on as they are: the telling notes them, and keeps the core's refusal)
        let its_own = told.blames_antt() || matches!(it.matter, Matter::BySession(_));
        if self.lacks || told.kind != words::kind(it.kind()) && !its_own {
            let text = self.el.written_briefly(span(it.at));
            let at = if text.is_empty() {
                text
            } else {
                format!(", at `{text}`")
            };
            told = plainly(it, &format!("{at}; its terms cannot be shown"));
        }
        let mut told = self.asides(it, told);
        if let Some(text) = it.text {
            told = self.of_a_member(text, told);
            told = told.came_out_of(self.back.nodes[text.ix()].0);
        }
        Some(match it.open {
            Some(Meta::Blank(b)) => told.about(self.meta(b)),
            Some(Meta::Level(k)) => told.about_a_level(self.level_meta(k)),
            None => told,
        })
    }

    // ---- names and places

    fn arena(&self, number: u32) -> &'a Ast {
        let mut all = self.back.decls.iter().map(|it| &it.ast);
        all.find(|it| it.tree() == number).unwrap_or(self.el.ast)
    }

    /// The node at this place, whose arena is in hand from now on.
    pub fn node(&mut self, at: Place) -> Option<TmRef> {
        let in_hand = self
            .in_hand
            .filter(|e| self.tree.at(*e) == at)
            .map(|e| e.ix());
        let placed = || self.placed.get(&(at.start, at.end)).copied();
        let (arena, node) = self.back.nodes[in_hand.or_else(placed)?];
        self.el.in_arena(self.arena(arena));
        Some(node)
    }

    pub fn root(&self) -> Cx {
        self.root.cx.clone()
    }

    /// What the kernel said.
    pub fn said(&self, it: antt_tree::finding::Said) -> &'t Refusal {
        &self.said[it.0 as usize]
    }

    pub fn tok(&self, x: Var) -> TokIx {
        self.back.vars[x.ix()]
    }

    fn own_con(&self, d: DeclId, k: u32) -> &'t str {
        let tree = self.tree;
        match tree[d].kind {
            DeclKind::Data { cons, .. } => tree.name(tree[cons][k as usize].name.name),
            _ => "_",
        }
    }

    fn spelled(&self, n: Sym) -> &'t str {
        self.names.get(&n.0).copied().unwrap_or("_")
    }

    /// Its bare name.
    pub fn text(&self, it: Thing) -> String {
        match it {
            Thing::Decl(_) | Thing::OwnCon(..) => {
                antt_text::names::bare(&self.declared_as(it)).into()
            }
            _ => self.declared_as(it),
        }
    }

    /// [`Self::text`], behind the named blocks in which it is declared.
    pub(super) fn declared_as(&self, it: Thing) -> String {
        let tree = self.tree;
        match it {
            Thing::Item(g) | Thing::Field(g, _) => self.el.name_of_the_row(GlobalId(g.0)).into(),
            Thing::Decl(d) => tree.name(tree[d].name.name).into(),
            Thing::OwnCon(d, k) => self.own_con(d, k).into(),
            Thing::Var(x) => tree.name(tree[x].name).into(),
            Thing::Written(at) => self.el.written_at(span(at)).into(),
            Thing::Text(n) | Thing::Label(n, _) => tree.name(n).into(),
            Thing::Bare(n) | Thing::Implicit(n) | Thing::Instance(n) => self.spelled(n).into(),
            Thing::Position(k) => k.to_string(),
            Thing::None => "_".into(),
        }
    }

    /// An item by its row; anything else bare.
    pub fn named(&self, it: Thing) -> NamedItem {
        match it {
            Thing::Item(g) => self.el.named_by_its_row(GlobalId(g.0)),
            Thing::Var(x) => self.el.named_at(self.tok(x)),
            Thing::Written(_) => self.el.named_so(&self.text(it), None),
            Thing::Implicit(_) | Thing::Instance(_) => self.el.named_implicit(&self.binder(it)),
            Thing::Label(_, instance) => {
                (self.el.named_bare(&self.text(it), None)).of_an_instance(instance)
            }
            Thing::Position(_) => self.el.label_named(&self.text(it)),
            _ => self.el.named_bare(&self.text(it), None),
        }
    }

    pub fn binder(&self, it: Thing) -> ImplicitBinder {
        ImplicitBinder {
            name: self.text(it),
            instance: matches!(it, Thing::Instance(_)),
        }
    }

    fn kernel_name(&self, text: &str) -> Name {
        match text {
            "_" => self.el.anon(),
            _ => self.el.terms().name(text),
        }
    }

    // ---- terms and contexts

    /// The term of this number, over the core's context, with our metavariables.
    fn term(&mut self, number: u32) -> TmId {
        let Some(&Some(t)) = self.nodes.get(number as usize) else {
            // (what was too long to read is left out of the words, which stand)
            self.lacks |= number != u32::MAX;
            if self.el.metas.left_out.is_none() {
                let (any, origin) = (self.any_type(), self.stand_in(Span::default()));
                let m = self.el.metas.fresh(&self.root.cx, self.st, any, origin).0;
                self.el.metas.is_not_owed(m);
                self.el.metas.left_out = Some(m);
            }
            return self.st.left_out();
        };
        let t = self.with_metas(t);
        subjects_in_place(self.el.terms(), self.st, t)
    }

    fn with_metas(&mut self, t: TmId) -> TmId {
        let ts = self.el.terms();
        let (mut met, mut helper, mut others) = (Vec::new(), false, Vec::new());
        let some = !self.el.where_names.is_empty();
        ts.for_each_reachable(&[t], |_, node| {
            helper |= matches!(node, Tm::Def(d, _) if self.helpers.contains_key(&d.0));
            if let (Tm::Def(d, _), true) = (node, some) {
                others.push(d);
            }
            if let Tm::Meta(MetaId(m @ FIRST_BLANK..)) = node {
                met.push(m - FIRST_BLANK);
            }
        });
        for d in others {
            helper |= self.a_helper_out_of_view(d);
        }
        if met.is_empty() && !helper {
            return t;
        }
        met.sort_unstable();
        met.into_iter().for_each(|b| _ = self.meta(Blank(b)));
        put_metas(
            ts,
            self.st,
            t,
            &mut self.put,
            (&self.metas, &self.helpers, &self.instead),
        )
    }

    fn eval(&mut self, here: &Here, t: TmId) -> Val {
        let t = self.moved(here, t);
        let (ts, v, mut head) = (self.el.terms(), here.cx.k.lazy(self.st, t), t);
        while let Tm::App(f, _) = ts.get(head) {
            head = f;
        }
        // (what a type is shows at sight)
        match ts.get(head) {
            Tm::Def(..) | Tm::DataTy(..) | Tm::RecordTy(..) => self.st.m.open(v),
            _ => v,
        }
    }

    /// `t`, a term over the core's context, as one over ours.
    fn moved(&mut self, here: &Here, t: TmId) -> TmId {
        let (theirs, ours) = (here.levels.len() as u32, here.cx.lvl().0);
        let ts = self.el.terms();
        let t = match theirs == ours {
            true => t,
            false => termmap::map_vars_of_a_graph(ts, self.st, t, &mut |_, under, i| {
                let level = here.levels[termmap::level_if_free(theirs, under, i)? as usize];
                Some(ts.add(Tm::Var(Ix(ours - 1 - level + under))))
            }),
        };
        let written = |level: &u32| here.cx.writable_at_levels(ts, &[Some(*level)])[0].is_some();
        let level = here.holds.0.filter(|it| !here.holds.1 && written(it));
        let t = level.map_or(t, |level| as_assumed(ts, self.st, t, ours - 1 - level));
        let lets = &here.functions_of_blanks;
        if lets.is_empty() {
            return t;
        }
        termmap::map_nodes_of_a_graph(ts, self.st, t, false, &mut |_, under, node| {
            let (m, at) = open_at(ts, node, ours + under)?;
            let fits = |it: &&(u32, Rc<OpenAt>)| it.1.0 == m && at.starts_with(&it.1.1);
            let var = |level: u32| ts.add(Tm::Var(Ix(ours + under - 1 - level)));
            let applied = |(level, its): &(u32, Rc<OpenAt>)| {
                (at[its.1.len()..].iter()).fold(var(*level), |f, &x| ts.add(Tm::App(f, var(x))))
            };
            let named = lets.iter().filter(fits).last().filter(|it| written(&it.0));
            Some(named.map_or(node, applied))
        })
    }

    fn here(&mut self, at: Context) -> Here {
        self.here_but(at, &[])
    }

    /// `dead`: the core's levels, rising, whose types are not to be read.
    fn here_but(&mut self, at: Context, dead: &[u32]) -> Here {
        let (steps, mut fronts) = (&self.made.told.steps, vec![0]);
        for &level in dead {
            let (front, next) = (fronts[fronts.len() - 1], self.unread.len() as u32 + 1);
            fronts.push(*self.unread.entry((front, level)).or_insert(next));
        }
        let key = |t: &Self, k: u32| {
            (
                k,
                fronts[dead.partition_point(|d| *d < t.depths[k as usize].0)],
            )
        };
        let (mut todo, mut next) = (Vec::new(), at);
        let mut here = loop {
            let Some(k) = next else {
                break self.root.clone();
            };
            match self.contexts.get(&key(self, k)) {
                Some(known) => break known.clone(),
                None => todo.push(k),
            }
            next = steps[k as usize].0;
        };
        while let Some(k) = todo.pop() {
            let after = todo.last().map(|next| &steps[*next as usize].1);
            let level = here.levels.len() as u32;
            let unread = dead.binary_search(&level).is_ok();
            let how = (unread, self.decided.contains(&k));
            here = self.step(here, &steps[k as usize].1, after, how);
            // (a kept context copies its lists' spines, one pointer for 64 entries)
            self.st.step_by(u64::from(level / 64));
            self.st.m.holds_beside(level as usize / 2);
            self.contexts.insert(key(self, k), here.clone());
        }
        if let Some(leaf) = at.and_then(|k| self.depths[k as usize].1)
            && let (leaf, front @ 1..) = key(self, leaf)
            && self.served_at.insert((leaf, front))
        {
            let below: Rc<[u32]> =
                dead[..dead.partition_point(|d| *d < self.depths[leaf as usize].0)].into();
            let at = |it: Shown| self.made.told.shown[it.0 as usize].1;
            let its =
                |it: &&[Shown; 2]| at(it[0]).and_then(|k| self.depths[k as usize].1) == Some(leaf);
            let its = Vec::from_iter(
                self.made
                    .told
                    .served
                    .iter()
                    .filter(its)
                    .map(|it| (*it, below.clone())),
            );
            self.to_serve.extend(its);
        }
        here
    }

    fn step(
        &mut self,
        mut here: Here,
        step: &Step<u32>,
        after: Option<&Step<u32>>,
        (unread, decided): (bool, bool),
    ) -> Here {
        let ours = |here: &Here, level: u32| Lvl(here.levels[level as usize]);
        let written = |t: &Self, x: Var| {
            let tok = t.tok(x);
            (t.el.binder_name(tok), t.el.binder_id(tok))
        };
        let cx = here.cx.clone();
        match *step {
            Step::Bind {
                var,
                name,
                ty,
                value,
                stated,
                inserted,
            } => {
                let stated = (stated && !unread).then(|| self.term(ty));
                let stated = stated.map(|it| self.moved(&here, it));
                let shown = self.kernel_name(self.spelled(name));
                let node = self.nodes.get(ty as usize).copied().flatten();
                let a_sort = |t| {
                    matches!(
                        self.el.terms().get(t),
                        Tm::IType | Tm::CofType | Tm::PrfType(_)
                    )
                };
                // (a blank that is under way is not come back to)
                let reads = |t| {
                    let mut not = self.el.terms().get(t) == Tm::Prf;
                    let under_way = |m: u32| {
                        m.checked_sub(FIRST_BLANK)
                            .is_none_or(|b| self.under_way.contains(&b))
                    };
                    (self.el.terms()).for_each_reachable(&[t], |_, it| {
                        not |= matches!(it, Tm::Meta(MetaId(m)) if under_way(m))
                    });
                    !not
                };
                let untold = unread && !node.is_some_and(a_sort);
                let reads = untold && node.is_some_and(reads);
                let (ty, value) = match untold {
                    true if reads => {
                        let ty = self.term(ty);
                        (self.eval(&here, ty), None)
                    }
                    true => (self.any_type(), None),
                    false => {
                        let (ty, value) = (self.term(ty), value.map(|it| self.term(it)));
                        (self.eval(&here, ty), value)
                    }
                };
                let function = match after {
                    Some(&Step::Mark(Mark::Function { level, decl })) => {
                        (level == here.levels.len() as u32).then_some(decl)
                    }
                    _ => None,
                };
                // (a recursive field, in a face of its constructor)
                let no_entry = unread && node.is_some_and(|ty| self.el.terms().get(ty) == Tm::Prf);
                here.cx = match (value, var.map(|x| written(self, x)), function) {
                    (Some(value), named, _) => {
                        let value = self.moved(&here, value);
                        let v = match decided {
                            true => cx.k.eval(self.st, value),
                            false => self.st.put_off(cx.k.env(), value),
                        };
                        match named {
                            Some((x, id)) if decided => cx.define(self.st, x, id, ty, v),
                            Some((x, id)) => {
                                let of = a_blank_under_lambdas(self.el.terms(), value, cx.lvl().0);
                                // (put off, so that an application prints the let's name)
                                let env = cx.k.env();
                                let v = of.as_ref().map_or(v, |it| self.st.put_off(env, it.0));
                                if let Some((_, it)) = of {
                                    here.functions_of_blanks.push((cx.lvl().0, it.into()));
                                }
                                cx.define_shown(self.st, x, id, ty, v, value, stated)
                            }
                            None if decided => cx.define_hidden(self.st, shown, ty, v),
                            None => {
                                let (ty_tm, definition) = (None, Some(value));
                                let so = super::AsElaborated {
                                    ty: ty_tm,
                                    definition,
                                };
                                let inner = cx.define_hidden_as(self.st, shown, ty, v, so);
                                let (ts, forms) = (self.el.terms(), self.el.unfolds.as_ref());
                                match forms.is_some_and(|it| it.named_in(ts, &[value])) {
                                    true => inner.with_the_whole(cx.lvl(), value),
                                    false => inner,
                                }
                            }
                        }
                    }
                    _ if matches!(node.map(|it| self.el.terms().get(it)), Some(Tm::PrfType(_))) => {
                        cx.with_kernel(cx.k.bind(self.st, shown, ty))
                    }
                    (None, _, Some(decl)) => self.bind_function(&mut here, decl, ty),
                    (None, Some(_), _) if no_entry => cx.bind_hidden(self.st, shown, ty),
                    (None, Some((x, id)), _) => cx.bind_written(self.st, x, id, shown, ty, None),
                    (None, None, _) if inserted => {
                        let it =
                            (self.el.toks).passed_over(self.spelled(name), None, Span::default());
                        cx.bind_id(self.st, shown, self.el.binder_id(it), ty)
                    }
                    (None, None, _) => cx.bind_hidden(self.st, shown, ty),
                };
                if unread {
                    here.cx = here.cx.leaving_behind([cx.lvl()]);
                    // (a goal lists nothing at a type that it does not have)
                    if untold && !reads {
                        here.cx = here.cx.displaying([cx.lvl()], [], []);
                    }
                    if let Some((x, id)) = var.filter(|_| no_entry).map(|x| written(self, x)) {
                        here.cx = here.cx.bind_phantom(id, (x != self.el.anon()).then_some(x));
                    }
                }
                if let Some(names) = var
                    .map(|x| self.behind_a_star(x, ty))
                    .filter(|it| !it.is_empty())
                {
                    here.cx = here.cx.claiming(names, None);
                }
                if let Some(skeleton) = var.and_then(|x| self.of_a_field(x)) {
                    here.cx = here.cx.clone().read_by(cx.lvl(), &skeleton);
                }
                here.levels.push(cx.lvl().0);
                if value.is_none() {
                    here.variables.push(cx.lvl().0);
                }
            }
            Step::Rename { var, level } => {
                let (x, id) = written(self, var);
                here.cx = cx.alias(ours(&here, level), x, id);
            }
            Step::Solved { var, term, ty } => {
                let ((x, id), term, ty) = (written(self, var), self.term(term), self.term(ty));
                let (v, ty) = (self.eval(&here, term), self.eval(&here, ty));
                here.cx = cx.define(self.st, x, id, ty, v);
            }
            Step::NoEntry { var } => {
                let (x, id) = written(self, var);
                here.cx = cx.bind_phantom(id, (x != self.el.anon()).then_some(x));
            }
            Step::OutOfReach { var } => {
                let level = cx.slot(written(self, var).1).flatten().map(|it| it.0);
                here.cx = cx.displaying([], level, []);
            }
            Step::Assume { face } => {
                let face = self.term(face);
                let face = self.moved(&here, face);
                let first = cx.lvl().0 == 0 && cx.assumed.is_empty() && !here.in_a_form;
                match first.then(|| self.under_the_line(face)).flatten() {
                    Some(under) => (here.cx, here.symbols) = under,
                    None => {
                        let ts = self.el.terms();
                        for part in antt_text::copy::conjuncts(ts, face) {
                            match ts.get(part) {
                                Tm::Var(i) => {
                                    let it = Some(cx.lvl().0 - 1 - i.0);
                                    let another = here.holds.0.is_some_and(|was| Some(was) != it);
                                    here.holds = (it, here.holds.1 || another);
                                }
                                Tm::CofEq(..) => here.holds.1 = true,
                                _ => {}
                            }
                        }
                        here.cx = self.assuming(&cx, face)
                    }
                }
            }
            Step::Mark(Mark::Form) => here.in_a_form = true,
            Step::Mark(Mark::Header(k)) => here.header = Some(k as usize),
            Step::Mark(Mark::Helper { decl, call }) => self.helper(&mut here, decl, call),
            Step::Mark(Mark::Opened {
                decl,
                value,
                ty,
                ref fields,
            }) => self.an_open_line(&here, decl, [value, ty], fields),
            Step::Mark(ref mark) => here.cx = self.marked(&here, mark),
        }
        here
    }

    /// For an entry whose type is not told.
    fn any_type(&mut self) -> Val {
        let zero = self.st.m.level_nat(0);
        self.st.m.universe_at(zero)
    }

    /// A `where` function is shown through, as a metavariable that is solved.
    fn helper(&mut self, here: &mut Here, decl: DeclId, call: u32) {
        let Some(&Some(call)) = self.nodes.get(call as usize) else {
            return;
        };
        let (ts, depth, mut at) = (self.el.terms(), here.cx.lvl().0, Vec::new());
        let mut head = call;
        while let Tm::App(f, a) = ts.get(head) {
            at.push(match ts.get(a) {
                Tm::Var(i) => meta::SpineAt::Var(here.levels[here.levels.len() - 1 - i.0 as usize]),
                Tm::Prf => meta::SpineAt::Prf,
                _ => return,
            });
            head = f;
        }
        at.reverse();
        let (def, closed) = match ts.get(head) {
            Tm::The(ty, body) => {
                let both = [ty, body].map(|t| self.with_metas(t));
                if both
                    .iter()
                    .any(|t| super::names_a_variable(ts, *t, FIRST_BLANK))
                {
                    return;
                }
                (None, both)
            }
            Tm::Def(d, _) => {
                let body = self.el.def_body_read(d).and_then(|it| it.term());
                let Some((its, body)) = self.el.def_read(d).zip(body) else {
                    return;
                };
                (Some(d), [its.ty, body].map(|t| self.with_metas(t)))
            }
            _ => return,
        };
        let scoped = self.back.decls[decl.ix()];
        let ScopedKind::Function { name: tok, ty, .. } = scoped.kind else {
            return;
        };
        let (name, site) = (self.el.text(tok).to_string(), self.el.toks.span(tok));
        let closed = meta::ClosedDefinition::as_told(closed, at, depth);
        let origin = Origin::Lifted {
            name: name.clone(),
            site,
        };
        let lifted = (self.el.metas).define_closed(&here.cx, self.st, closed, origin);
        self.helpers.extend(def.map(|d| (d.0, lifted.meta)));
        let around = self.el.in_arena(&scoped.ast);
        let telescope = self.el.skeleton(ty);
        self.el.back_to(around);
        let once = self
            .el
            .where_names
            .iter()
            .filter(|it| ***it == *name)
            .count()
            <= 1;
        let it = super::lift::WhereFn {
            name,
            lifted,
            determined: (self.of_a_helper(decl)).unwrap_or(vec![How::UNKNOWN; telescope.len()]),
            telescope,
            at: tok,
            shown_from: (once && self.el.toks.generated(tok).is_none()).then_some(depth),
        };
        here.helpers.insert(tok, it);
    }

    /// As [`Self::helper`], for one of the group's that no context tells of. Whether `d` is one.
    fn a_helper_out_of_view(&mut self, d: antt_terms::syntax::DefId) -> bool {
        self.st.m.meter.probe();
        use antt_text::names::{Made, Segment, segments};
        #[expect(clippy::disallowed_methods, reason = "the group's own items")]
        let own = self
            .st
            .g
            .tail()
            .contains(&antt_terms::globals::ItemRef::Def(d));
        let Some(its) = self
            .el
            .def_read(d)
            .filter(|_| own && !self.helpers.contains_key(&d.0))
        else {
            return false;
        };
        let body = self.el.def_body_read(d).and_then(|it| it.term());
        let bound = segments(its.name).rev().nth(1) == Some(Segment::Made(Made::Where));
        let Some(body) = body.filter(|_| bound) else {
            return false;
        };
        let closed = [its.ty, body].map(|t| self.with_metas(t));
        let closed = meta::ClosedDefinition::as_told(closed, Vec::new(), 0);
        let name = its.name.rsplit('.').next().unwrap_or_default().to_string();
        let (origin, root) = (
            Origin::Lifted {
                name,
                site: Span::default(),
            },
            self.root(),
        );
        let lifted = (self.el.metas).define_closed(&root, self.st, closed, origin);
        self.helpers.insert(d.0, lifted.meta);
        true
    }

    /// How the implicit places of a `where` function are determined.
    fn of_a_helper(&self, decl: DeclId) -> Option<Vec<Option<How>>> {
        let told = self.made.told.determined.iter().find(|it| it.0 == decl);
        told.map(|it| crate::trees::rows::old_determined(&it.1))
    }

    fn the_forms_that_were_put(&mut self) {
        use antt_text::names::Made;
        let (el, first) = (&*self.el, self.declared_as(Thing::Decl(self.tree.root())));
        let owner = format!("{}{first}", el.seen.prefix());
        let plan = |name: String| {
            let entry = el.seen.definition_met(&name)?;
            let (ty, body) = (el.def_read(entry)?.ty, el.def_body_read(entry)?.term());
            Some(super::unfold::Plan {
                entry,
                name,
                ty,
                body,
            })
        };
        let most = self.tree.tms() as u32;
        let names = (1..=most).map(|k| Made::Form(k).below(&owner));
        let both = names.flat_map(|it| [Made::Unfolding.below(&it), it]);
        let plans = both.filter_map(plan).collect();
        self.el.unfolds = Some(super::unfold::Lifts::as_put(plans));
    }

    /// The sealed definitions that the text names up to the refusal, those that it unfolds, and those whose bodies were read.
    fn what_the_text_mentions(&mut self) {
        use antt_tree::syntax::{Tm as Text, TmId as Node};
        let (tree, until) = (self.tree, self.made.stop.as_ref().map(|it| it.at.end));
        let in_a_body = until.filter(|_| tree.decls() == 1);
        let mut lines =
            Vec::from_iter((0..tree.decls()).map(|d| tree[DeclId::new(d)].sealing.unfolding));
        let (mut named, mut has_forms) = (Vec::new(), false);
        // (the instances in scope are listed in the tree, and are no part of the text)
        let mut listed = crate::hash::Set::new();
        let lists =
            (tree.instances.iter()).flat_map(|it| tree[it.above_blocks].iter().chain([&it.here]));
        for &name in lists.flat_map(|it| tree[it.names].iter().chain(&tree[it.not_admitted])) {
            tree.walk(name, |it| listed.insert(it));
        }
        for e in (0..tree.tms())
            .map(Node::new)
            .filter(|it| !listed.contains(it))
        {
            match tree[e] {
                Text::Global(g, _) | Text::FromOutside(g) => named.push((tree.at(e), g)),
                Text::Unfold(names, _) => {
                    has_forms = true;
                    lines.push(names);
                }
                _ => {}
            }
        }
        if has_forms {
            self.the_forms_that_were_put();
        }
        named.retain(|it| in_a_body.is_none_or(|end| it.0.start <= end));
        named.sort();
        for (_, g) in named {
            if let super::KernelRef::Sealed(c) = self.el.seen.row(GlobalId(g.0)).kernel {
                self.el.met_sealed(c);
            }
        }
        for it in lines.into_iter().flat_map(|line| &tree[line]) {
            if let Some(c) = self.el.seen.row(GlobalId(it.item.0)).opens_by() {
                let its = self.el.guard_of(c);
                (self.el.named_to_unfold).extend(its.iter().map(|d| (*d, c, span(it.at))));
            }
        }
        let refused = self.made.stop.is_some();
        for &(found, at, [head, binder]) in self.made.told.looked_up.iter().filter(|_| refused) {
            let (cx, found, state) = (self.cx(found), self.tm(found), self.el.signature_state);
            self.arrive_at(at);
            let of = (self.head_name(head, at), self.binder(binder));
            let mut all = Vec::new();
            (self.el.terms()).for_each_reachable(&[found], |_, it| {
                all.extend(if let Tm::Def(d, _) = it {
                    Some(d)
                } else {
                    None
                })
            });
            for d in all {
                let row = self.el.seen.row_of_kernel(&[super::KernelRef::Sealed(d)]);
                if row.is_some_and(|it| it.instance) {
                    self.el.met_sealed(d);
                }
            }
            self.el.was_looked_up(&cx, (found, span(at)), of);
            self.el.signature_state = state;
        }
        let read = self.made.told.bodies_read.iter().map(|d| DefId(*d));
        self.el.bodies_read.list().1.extend(read.clone());
        self.el.read_in_the_run.list().1.extend(read);
    }

    fn clauses_and_cases(&mut self) {
        use antt_tree::syntax::{Tm as Text, TmId as Node};
        let tree = self.tree;
        if self.made.told.waiting.is_empty() {
            return;
        }
        for d in (0..tree.decls()).map(DeclId::new) {
            // (a `where` function's clause is no case of the match around it)
            let of_the_group = d == tree.root()
                || matches!(tree[tree.root()].kind, DeclKind::Mutual(all) if tree[all].contains(&d));
            if let DeclKind::Function { clauses, .. } = tree[d].kind
                && (of_the_group || clauses.len() > 1)
            {
                (tree[clauses].iter()).for_each(|c| self.el.metas.a_clause_is_read(span(c.at)));
            }
        }
        for e in (0..tree.tms()).map(Node::new) {
            if let Text::Elim { cases, .. } = tree[e] {
                for it in &tree[cases] {
                    let (start, end) = (tree.pat_at(it.pat).start, tree.at(it.body).end);
                    self.el.metas.a_clause_is_read(Span { start, end });
                }
            }
        }
    }

    fn an_open_line(&mut self, here: &Here, line: DeclId, [value, ty]: [u32; 2], fields: &[u32]) {
        let tree = self.tree;
        let DeclKind::Open { value: text, .. } = tree[line].kind else {
            unreachable!("an open line")
        };
        let ScopedKind::Open { names, .. } = &self.back.decls[line.ix()].kind else {
            unreachable!("an open line")
        };
        let clauses = (0..tree.decls()).flat_map(|d| match tree[DeclId::new(d)].kind {
            DeclKind::Function { clauses, .. } => &tree[clauses],
            _ => &[],
        });
        let Some(clause) = { clauses }.find(|c| tree[c.wheres].contains(&line)) else {
            return;
        };
        let (mut whole, mut blocks) = (span(clause.at), vec![clause.wheres]);
        whole.end = whole.end.max(tree.at(text).end);
        while let Some(block) = blocks.pop() {
            for &g in &tree[block] {
                if let DeclKind::Function { clauses, .. } = tree[g].kind {
                    whole.end = tree[clauses]
                        .iter()
                        .fold(whole.end, |end, c| end.max(c.at.end));
                    blocks.extend(tree[clauses].iter().map(|c| c.wheres));
                }
            }
        }
        let (lacked, value, ty) = (
            std::mem::take(&mut self.lacks),
            self.term(value),
            self.term(ty),
        );
        let its_own = self.el.labels_from_a_name(value).len();
        let labels = |field: &u32| {
            let field = self.term(*field);
            Vec::from_iter(self.el.labels_from_a_name(field).into_iter().skip(its_own))
        };
        let names = names
            .iter()
            .map(|it| it.name)
            .zip(fields.iter().map(labels))
            .collect();
        let value = (
            self.moved(here, value),
            here.cx.lvl().0,
            self.eval(here, ty),
        );
        if !std::mem::replace(&mut self.lacks, lacked) {
            let clause = whole;
            (self.el.opened_in_clauses).push(super::OpenedInAClause {
                clause,
                value,
                names,
            });
        }
    }

    /// The implicit places of a field of the record that is being declared.
    fn of_a_field(&mut self, x: Var) -> Option<Vec<Option<ImplicitBinder>>> {
        let DeclKind::Record { fields, .. } = self.tree[self.tree.root()].kind else {
            return None;
        };
        let ty = self.tree[fields].iter().find(|f| f.var == x)?.ty;
        let skeleton = self.el.skeleton(self.back.nodes[ty.ix()].1);
        skeleton.iter().any(Option::is_some).then_some(skeleton)
    }

    /// The names that `open x use *` under this field may bring, as far as the declarations show them.
    fn behind_a_star(&mut self, x: Var, ty: Val) -> Vec<Name> {
        let (tree, ts, mut all) = (self.tree, self.el.terms(), Vec::new());
        let DeclKind::Record { fields, lines, .. } = tree[tree.root()].kind else {
            return all;
        };
        let line = tree[fields]
            .iter()
            .zip(&tree[lines])
            .find(|it| it.0.var == x);
        let star = line
            .and_then(|it| it.1.opened)
            .is_some_and(|it| it.1.is_empty());
        let mut todo = match star.then(|| view(self.st, ty)) {
            Some(View::Record { id, .. }) => vec![id],
            _ => Vec::new(),
        };
        while let Some(id) = todo.pop() {
            let fields = self.el.record_read(id).expect("admitted").fields;
            for k in 0..fields.len() {
                let (label, mut ty) = ts.field(fields, k);
                all.push(label);
                if self.el.seen.field_is_opened(id, k) == Some(true) {
                    let listed = self.el.seen.lends(id, k);
                    all.extend(listed.iter().map(|it| ts.name(&it.name)));
                    while let Tm::App(head, _) = ts.get(ty) {
                        ty = head;
                    }
                    if let (Tm::RecordTy(next, _), []) = (ts.get(ty), listed) {
                        todo.push(next);
                    }
                }
            }
        }
        all
    }

    fn bind_function(&mut self, here: &mut Here, decl: DeclId, ty: Val) -> Cx {
        let cx = &here.cx;
        let scoped = self.back.decls[decl.ix()];
        let ScopedKind::Function { name, ty: text, .. } = &scoped.kind else {
            unreachable!("a function")
        };
        let around = self.el.in_arena(&scoped.ast);
        let skeleton = self.el.skeleton(*text);
        self.el.back_to(around);
        let (tree, root) = (self.tree, self.tree.root());
        let member = match tree[root].kind {
            DeclKind::Mutual(all) => tree[all].iter().position(|it| *it == decl),
            _ => (decl == root).then_some(0),
        };
        let row = member.and_then(|k| self.made.rows.get(k));
        let how = row.map(|it| crate::trees::rows::old_determined(&it.determined));
        let how = how.or_else(|| self.of_a_helper(decl));
        let how = how.filter(|it| it.len() >= skeleton.len());
        let mut told = how.map_or(Vec::new(), |it| {
            super::determined::told_among_the_last(&it, skeleton.len())
        });
        // (what gets smaller at a call is read off the call's text, so a print writes each implicit argument on which a clause matches)
        if let DeclKind::Function { clauses, .. } = tree[decl].kind {
            use antt_tree::syntax::{ArgPat, Pat};
            let lists = tree[clauses].iter().filter_map(|it| it.pats);
            for pat in lists.flat_map(|it| &tree[it]) {
                if let ArgPat::Named(label, p) = *pat
                    && !matches!(tree[p], Pat::Var(_) | Pat::Blank)
                    && let name = tree.name(label.label.name)
                    && let Some(k) = (skeleton.iter())
                        .position(|it| it.as_ref().is_some_and(|it| it.name == name))
                    && let Some(told) = told.get_mut(k)
                {
                    *told = super::determined::Told::BY_NONE;
                }
            }
        }
        let DeclKind::Function { ty: mut rest, .. } = tree[decl].kind else {
            unreachable!("a function")
        };
        let mut arguments = Vec::new();
        while let antt_tree::syntax::Tm::Pi(binders, cod) = tree[rest] {
            let named = tree[binders].iter().flat_map(|b| &tree[b.vars]);
            arguments.extend(named.map(|x| self.kernel_name(tree.name(tree[*x].name))));
            rest = cod;
        }
        let cx = cx.before_a_match(arguments.into_iter());
        let shown = self.el.name_in_hand(*name);
        let bound = cx.bind_function(self.st, shown, ty, &skeleton, &told);
        let it = (*name, cx.lvl(), skeleton, bound.k.entries(), told);
        self.el.were_in_hand.push(it.clone());
        here.functions.push(it);
        bound.leaving_behind([cx.lvl()])
    }

    /// The root under `face`, if that is the symbols of the `unfolding` line.
    fn under_the_line(&mut self, face: TmId) -> Option<(Cx, super::LineSymbols)> {
        let ts = self.el.terms();
        let (mut symbols, mut only) = (Vec::new(), true);
        ts.for_each_reachable(&[face], |_, node| match node {
            Tm::CofSym(d) => symbols.push(d),
            Tm::CofAnd(..) => {}
            _ => only = false,
        });
        let segments = |name| Vec::from_iter(antt_text::names::segments(name));
        symbols.sort_by_cached_key(|d| self.el.def_read(*d).map(|it| segments(it.name)));
        if only && self.under_the_line.is_none() {
            let under = self
                .el
                .under_symbols(&self.root.cx, self.st, &mut symbols)?;
            self.under_the_line = Some((under, self.el.body_symbols.borrow().clone()));
        }
        self.under_the_line.clone().filter(|_| only)
    }

    fn assuming(&mut self, cx: &Cx, face: TmId) -> Cx {
        let phi = self.el.cof_val(cx, self.st, face);
        match self.el.branches(cx, self.st, phi) {
            Branches::Split(mut one) if one.len() == 1 => {
                cx.assuming(one.pop().expect("one branch").1, face)
            }
            _ => cx.clone(),
        }
    }

    fn marked(&mut self, here: &Here, mark: &Mark<u32>) -> Cx {
        let (cx, ours) = (&here.cx, |level: u32| Lvl(here.levels[level as usize]));
        match *mark {
            Mark::Leaf(ref it) => self.at_a_leaf(here, it),
            Mark::Calls(ref it) => {
                (self.calls(here, it).into_iter()).for_each(|it| cx.has_the_hypotheses(it));
                cx.clone()
            }
            Mark::PassedOver(level, at) => {
                let ahead = level.checked_sub(here.levels.len() as u32);
                let level = ahead.map_or_else(|| ours(level), |n| Lvl(cx.lvl().0 + n));
                cx.passing_over(std::iter::once((level, span(at))))
            }
            Mark::SectionsPlace(level) => cx.has_a_sections_place(ours(level)),
            Mark::Function { .. } | Mark::Helper { .. } | Mark::Opened { .. } => cx.clone(),
            Mark::Form | Mark::Header(_) => cx.clone(),
            Mark::Argument(name) => cx.before_the_argument(self.kernel_name(self.spelled(name))),
            Mark::Guest(e) => {
                let (arena, node) = self.back.nodes[e.ix()];
