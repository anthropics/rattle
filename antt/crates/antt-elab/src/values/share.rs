




















                    ..unf
                    ..unf
                    .binary_search_by_key(n, |f| f.number)
                    .borrow()
                    .borrow()
                    .for_each(|(a, b)| *a |= b),
                    .frames
                    .get(&it.term)
                    .is_ok()
                    .is_some_and(|it| *it >= 256);
                    .iter_mut()
                    .sizes
                    .state
                    .zip(known.iter())
                    _ => None,
                    a == b || r.m.conv_ty(q.lvl.max(it.q.lvl) as usize, a, b)
                    found[level as usize / 64] |= 1 << (level % 64);
                    in_position: true,
                    let [a, b] = [a, b].map(|ty| r.solved(ty));
                    let level = depth - 1 - (i - under);
                    long && all.formers && matches!(self.m.view(w), View::Pi(..) | View::RecTy(..));
                    sharing: None,
                    Some(antt_values::Sort::Kan(l)) => Some(self.m.universe_at(l)),
                && (itself || it.place == place)
                && it.needs.last().is_none_or(in_reach)
                &here,
                (_, Tm::Var(Ix(i))) => {
                (_, Tm::Var(Ix(i))) if i < under => {}
                (Some(known), _) => found
                .bound
                .entry((t, q.lvl))
                .extend([(x.term, self.out), (x.stands, self.out)]);
                .extend(frame.wants);
                .extend(std::iter::repeat_n(None, x.lift as usize));
                .max(all.state.borrow().frames[lowest].same_face_from);
                .or_default()
                _ => self.ts.push_children_under(t, under, &mut work),
                _ if !seen.insert((t, under)) => {}
                all.state
                all.state.borrow_mut().met.get_mut(&w).expect("found above")[k].asked = Some(asked);
                asked
                asked,
                at,
                continue;
                continue;
                continue;
                depth,
                done,
                done: it.done,
                face,
                face,
                How {
                How {
                let asked = { types }.find_map(|ty| self.bound_at(it, ty, all));
                let former =
                let long = all
                let mentions = self.mentions(t, q.lvl, &state.mentioned);
                let own = w.neutral().then(|| self.m.type_of(w).some()).flatten();
                let types = [own, it.place, universe].into_iter().flatten();
                let universe = match former.then(|| self.m.sort_of(it.q.lvl, w)) {
                lift: 0,
                needs,
                needs,
                None => i - under + self.out,
                number,
                number,
                place,
                q,
                q,
                q,
                rows.remove(0);
                same_face_from,
                self.levels.push(Some(self.out));
                self.m.kind_of(v),
                self.out += 1;
                self.step(None);
                Some(binder) => self.out - 1 - self.levels[binder as usize].expect("it is written"),
                Some(Kind::ExtLam | Kind::InS | Kind::VIn | Kind::Box | Kind::PathCon)
                stands,
                state.frames[at].wants.push(Shared { lift, ..shared });
                state.mentioned.insert(t, mentions.into());
                term: it.term,
                term: t,
                ty: read,
                w,
                w,
                wants,
                || it.place.zip(place).is_some_and(|(a, b)| {
                }
                })
                },
                },
                };
            && !matches!(
            && data.params.len() + data.levels as usize + con.indices.len() == 0
            && let (d, data, con, _) = self.m.con_of(c)
            (it.q.lvl, it.face) == (q.lvl, face)
            (self.way, self.out) = (before, self.out - more);
            )
            )
            );
            ..Unfolding::Nothing.into()
            .at
            .copied();
            .flatten()
            .flatten()
            .get(&(t, self.base + under))
            .into_iter()
            .then(|| self.type_at(at))
            // the lowest position above both places
            at,
            base: q.lvl,
            bound,
            else {
            for _ in 0..more {
            formers,
            here.needs.insert(at, *p);
            if at > lowest || !fits(self, it) {
            if rows.len() == MOST_ENTRIES {
            if self.size(t, &mut state.sizes) >= LEAST {
            if state.wanted.insert((number, it.term)) {
            itself
            let (done, needs, asked) = (state.counts[1], frame.needs.into(), None);
            let (number, depth, wants, needs) = (state.counts[0], q.lvl, Vec::new(), Vec::new());
            let (number, lift) = (state.frames[at].number, it.q.lvl - state.frames[at].depth);
            let above = |state: &State| state.frames.partition_point(|f| f.number < it.number);
            let asked = it.asked.unwrap_or_else(|| {
            let at = (all.state.borrow().frames.partition_point(under_all))
            let before = self.way;
            let before = self.way;
            let in_reach = |n| {
            let lowest = above(&all.state.borrow()).checked_sub(1);
            let part = self.go(r, part);
            let rows = state.met.entry(w).or_default();
            let same = state.frames.last().filter(|above| above.face == face);
            let same_face_from = same.map_or(state.frames.len(), |it| it.same_face_from);
            let Some((shared, top)) = asked.filter(|_| it.face == face) else {
            let Some(lowest) = lowest.filter(|&at| all.state.borrow().frames[at].face == face)
            let state = &mut *all.state.borrow_mut();
            let state = &mut *all.state.borrow_mut();
            let under_all = |f: &Entered| top.is_some_and(|top| f.depth <= top);
            lets.push((self.go(r, x.ty), self.go(r, x.term)));
            levels,
            match (known.get(&t), self.ts.get(t)) {
            needs_too(state, &[number]);
            number
            out: 0,
            part
            place = Some(self.m.data_value(d, con.sort, Lenv::NONE, &[]));
            plain,
            read = self.within(most, |r| r.quote_sharing(it.q, (None, ty), None))?;
            return n;
            return None;
            return self.quote_at_how(
            return Some(shared.stands);
            return t;
            return ts.add(Tm::Var(Ix(match under.checked_sub(1 + i) {
            return ts.add(Tm::Var(Ix(self.out - level - 1)));
            return written;
            rows.push(Met {
            self.bound
            self.bound.remove(&x.stands);
            self.bound.remove(&x.term);
            self.levels
            self.levels.truncate(under as usize);
            self.levels.truncate(under as usize);
            self.out += 1;
            self.quote_at_how(
            self.step();
            self.step();
            self.step(Some(Err(x.lift)));
            self.step(Some(Ok(x.term)));
            self.way = before;
            Shared {
            sharing: Some(&sharing),
            solved_except,
            state
            state,
            state.counts[0] += 1;
            state.counts[1] += 1;
            state.frames.push(Entered {
            t
            top,
            ts.rebuild(t, &parts)
            Vec::from_iter(here.filter(|x| x.term != t && !self.bound.contains_key(&x.term)));
            way: 0,
            ways,
            written,
            }
            }
            }
            }
            }
            }
            })));
            });
            });
            });
            },
            };
            };
            };
        !matches!(v.tag(), Tag::Con | Tag::Rec | Tag::Lam)
        &mut self,
        &mut self,
        &mut self,
        (self.size(read, &mut state.sizes) < size).then_some(())?;
        (ty, v): (Option<Val>, Val),
        (w, place, itself): (Val, Option<Val>, bool),
        ))
        // (a constructor of a data type with no parameter, level or index has one type)
        // (a type may share what the term shares)
        // (what gets no name stands at both places, if what it names is bound above this one)
        // (what is known of a part may hold binders of `t` itself)
        all: &Sharing,
        all: &Sharing,
        at: &At<'_>,
        binding.go(self, t)
        for (k, it) in rows.iter().enumerate() {
        for x in &here {
        for x in &here {
        found
        found[depth as usize / 64] &= (1 << (depth % 64)) - 1;
        here.sort_by_key(|x| x.done);
        if !frame.wants.is_empty() {
        if at.is_empty() {
        if let (None, View::Con(c, _)) = (place, self.m.view(w))
        if let Err(at) = here.needs.binary_search(p) {
        if let Some(&level) = self.bound.get(&t) {
        if let Some(&n) = known.get(&t) {
        if let Some(&written) = self.written.get(&(t, self.way)) {
        if let Tm::Var(Ix(i)) = ts.get(t) {
        if self.steps() <= q.until && size >= 256 && self.size(read, &mut state.sizes) > most {
        if served.is_none() {
        if w.tag() <= Tag::Lit || w.tag() == Tag::Var {
        known.insert(t, n);
        let (levels, bound, ways, written) = Default::default();
        let (mut lets, outside) = (Vec::new(), self.way);
        let (mut work, mut seen) = (vec![(t, 0)], antt_values::Set::default());
        let (plain, state) = Default::default();
        let (rows, face) = (all.state.borrow().met.get(&w)?.clone(), self.face.0);
        let (ts, under) = (r.ts, self.levels.len() as u32);
        let at = sharing.state.into_inner().bound;
        let bind = |body, (ty, term)| ts.add(Tm::Let(ts.name("s"), ty, term, body));
        let body = if parts.is_empty() {
        let face = self.face.0;
        let fits = |r: &mut Self, it: &Met| {
        let formers = !matches!(self.m.view(whole), View::Pi(..) | View::RecTy(..));
        let frame = state.frames.pop().expect("pushed above");
        let here = place.map_or(*at, At::Type);
        let here = self
        let how = How {
        let its = self.mentions(read, it.q.lvl, &state.mentioned);
        let itself = self.typed_by_itself(w);
        let most = size.saturating_mul(4).min(MOST_STEPS_FOR_A_TYPE);
        let mut binding = Binding {
        let mut found = vec![0u64; depth as usize / 64 + 1];
        let mut here =
        let mut mentions = (**state.mentioned.get(&it.term)?).clone();
        let mut place = if itself { None } else { self.type_at(at) };
        let mut read = self.quote_as_a_graph(q, ty, Unfolding::Nothing.into());
        let n = parts.fold(1u64, |n, it| n.saturating_add(self.size(it, known)));
        let next = self.ways.len() + 1;
        let number = {
        let parts = self.ts.children(t).into_iter();
        let parts = Vec::from_iter(ts.children_under(t).into_iter().map(|(part, more)| {
        let place = place.or_else(|| served.is_none().then(|| self.lazy_type(at)).flatten());
        let q = it.q.until(self.steps() + most);
        let same = rows.iter().rev().find(|it| {
        let served = self.met_before(q, (w, place, itself), all);
        let sharing = Sharing {
        let size = state.sizes[&it.term];
        let stands = self.ts.add(Tm::Var(Ix(u32::MAX - state.counts[2])));
        let state = &mut *all.state.borrow_mut();
        let state = &mut *all.state.borrow_mut();
        let t = self.quote_at_how(q, &ty.map_or(At::Unknown, At::Type), v, how);
        let t = served.unwrap_or_else(|| {
        let top = mentions.iter().rposition(|&it| it != 0);
        let top = top.map(|k| 64 * k as u32 + mentions[k].ilog2());
        let w = self.read_through(v, unf).v;
        let whole = self.force(v).v;
        let written = lets.into_iter().rfold(body, bind);
        matches!(at, At::Arg(..) | At::Type(_))
        mentions.iter_mut().zip(its).for_each(|(a, b)| *a |= b);
        n
        needs_too(&mut all.state.borrow_mut(), &same.needs);
        needs_too(state, &frame.needs);
        q: Q,
        q: Q,
        q: Q,
        r.step();
        return;
        self.m.deeper();
        self.out -= here.len() as u32;
        self.way = *self.ways.entry((self.way, step)).or_insert(next);
        self.way = outside;
        self.written.insert((t, self.way), written);
        solved_except: Option<&[MetaId]>,
        Some((
        Some(same.term)
        state.counts[2] += 1;
        state.mentioned.insert(stands, mentions.into());
        t
        unf: How<'_>,
        v: Val,
        while let Some((t, under)) = work.pop() {
        written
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
        }
        } else if self.steps() > q.until {
        } else {
        }));
        });
        })?;
        };
        };
        };
        };
        };
        };
    #[inline(never)]
    ) -> Option<TmId> {
    ) -> TmId {
    ) -> TmId {
    /// `v`, a type or a term of the type `ty`, with calls folded.
    /// a number for the way to here, which decides what is written for a term; by the way before its last step and that step
    /// a term that holds another has the higher number
    /// by the term of the position and its depth
    /// false where the whole is a function or record type: then such types get no names
    /// for what is no position: the own arguments of an eliminator
    /// how many more binders the first place stands under than the `let`
    /// How many nodes `t` has as a tree.
    /// how many stand above here in what is written
    /// How the term is bound at this type: not if it is small, or no larger than the type.
    /// Of each binder on the way, outermost first: how many stand above it in what is written. `None`: it is not written, since what is being written is bound above it.
    /// of each term bound on the way, and of what stands for it: how many stand above its `let`
    /// once it has been asked for again: how it is bound, and the highest level that it or its type mentions
    /// One position: its term is read unless what was read before serves.
    /// the first of the positions above under the same faces
    /// the positions above at which terms are bound that have placeholders here, lowest first
    /// The type of an argument's place.
    /// what stands at its other places: a variable with an index that no context is deep enough for
    asked: Option<Option<(Shared, Option<u32>)>>,
    at: Map<(TmId, u32), Vec<Shared>>,
    base: u32,
    bound: Map<(TmId, u32), Vec<Shared>>,
    bound: Map<TmId, u32>,
    counts: [u32; 3],
    depth: u32,
    done: u32,
    done: u32,
    face: u32,
    face: u32,
    fn bound_at(&mut self, it: &Met, ty: Val, all: &Sharing) -> Option<(Shared, Option<u32>)> {
    fn go(&mut self, r: &mut Reader<'_, '_>, t: TmId) -> TmId {
    fn lazy_type(&mut self, at: &At<'_>) -> Option<Val> {
    fn mentions(&mut self, t: TmId, depth: u32, known: &Map<TmId, Levels>) -> Vec<u64> {
    fn met_before(
    fn size(&mut self, t: TmId, known: &mut Map<TmId, u64>) -> u64 {
    fn step(&mut self, step: Option<Result<TmId, u32>>) {
    fn typed_by_itself(&self, v: Val) -> bool {
    for p in positions.iter().filter(|p| **p < here.number) {
    formers: bool,
    frames: Vec<Entered>,
    let Some(here) = state.frames.last_mut() else {
    levels: Vec<Option<u32>>,
    lift: u32,
    mentioned: Map<TmId, Levels>,
    met: Map<Val, Vec<Met>>,
    needs: Rc<[u32]>,
    needs: Vec<u32>,
    number: u32,
    number: u32,
    out: u32,
    place: Option<Val>,
    pub(crate) fn quote_sharing(
    pub(super) fn at_a_position(
    pub(super) plain: Written,
    q: Q,
    same_face_from: usize,
    sizes: Map<TmId, u64>,
    stands: TmId,
    state: RefCell<State>,
    term: TmId,
    term: TmId,
    ty: TmId,
    wanted: Set<(u32, TmId)>,
    wants: Vec<Shared>,
    way: usize,
    ways: Map<(usize, Option<Result<TmId, u32>>), usize>,
    written: Map<(TmId, usize), TmId>,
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
#[derive(Clone)]
#[derive(Clone, Copy)]
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A reading that keeps a value's sharing: what it meets again, at whatever depth, is bound once by a `let`, as high as the binders that it mentions allow, with no face between.
/// A position that the reading is in.
/// A set of levels.
/// A term that is to be bound, as it stands at its first place.
/// Lays the `let`s.
/// The fewest nodes that a term is written as if it gets a name.
/// The most steps that the reading of a `let`'s type may take.
/// The most terms that are kept for one value.
const LEAST: u64 = 16;
const MOST_ENTRIES: usize = 4;
const MOST_STEPS_FOR_A_TYPE: u64 = 65_536;
fn needs_too(state: &mut State, positions: &[u32]) {
impl Binding {
impl Reader<'_, '_> {
pub(crate) struct Sharing {
struct Binding {
struct Entered {
struct Met {
struct Shared {
struct State {
type Levels = Rc<Vec<u64>>;
use antt_terms::syntax::{Ix, MetaId, Tm, TmId};
use antt_values::{Kind, Lenv, Tag, Val, View};
use crate::hash::{Map, Set};
use std::cell::RefCell;
use std::rc::Rc;
use super::read::{At, How, Q, Reader, Unfolding, Written};
}
}
}
}
}
}
}
}
}
