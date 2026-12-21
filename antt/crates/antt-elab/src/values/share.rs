// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A reading that keeps a value's sharing: what it meets again, at whatever depth, is bound once by a `let`, as high as the binders that it mentions allow, with no face between.

use super::read::{At, How, Q, Reader, Unfolding, Written};
use crate::hash::{Map, Set};
use antt_terms::syntax::{Ix, MetaId, Tm, TmId};
use antt_values::{Kind, Lenv, Tag, Val, View};
use std::cell::RefCell;
use std::rc::Rc;

/// The fewest nodes that a term is written as if it gets a name.
const LEAST: u64 = 16;
/// The most terms that are kept for one value.
const MOST_ENTRIES: usize = 4;
/// The most steps that the reading of a `let`'s type may take.
const MOST_STEPS_FOR_A_TYPE: u64 = 65_536;

/// A set of levels.
type Levels = Rc<Vec<u64>>;

/// A position that the reading is in.
struct Entered {
    number: u32,
    depth: u32,
    face: u32,
    /// the first of the positions above under the same faces
    same_face_from: usize,
    wants: Vec<Shared>,
    /// the positions above at which terms are bound that have placeholders here, lowest first
    needs: Vec<u32>,
}

/// A term that is to be bound, as it stands at its first place.
#[derive(Clone, Copy)]
struct Shared {
    term: TmId,
    ty: TmId,
    /// what stands at its other places: a variable with an index that no context is deep enough for
    stands: TmId,
    /// a term that holds another has the higher number
    done: u32,
    /// how many more binders the first place stands under than the `let`
    lift: u32,
}

#[derive(Clone)]
struct Met {
    q: Q,
    face: u32,
    place: Option<Val>,
    term: TmId,
    number: u32,
    done: u32,
    needs: Rc<[u32]>,
    /// once it has been asked for again: how it is bound, and the highest level that it or its type mentions
    asked: Option<Option<(Shared, Option<u32>)>>,
}

#[derive(Default)]
struct State {
    frames: Vec<Entered>,
    counts: [u32; 3],
    met: Map<Val, Vec<Met>>,
    sizes: Map<TmId, u64>,
    mentioned: Map<TmId, Levels>,
    wanted: Set<(u32, TmId)>,
    /// by the term of the position and its depth
    bound: Map<(TmId, u32), Vec<Shared>>,
}

pub(crate) struct Sharing {
    /// false where the whole is a function or record type: then such types get no names
    formers: bool,
    /// for what is no position: the own arguments of an eliminator
    pub(super) plain: Written,
    state: RefCell<State>,
}

impl Reader<'_, '_> {
    /// `v`, a type or a term of the type `ty`, with calls folded.
    pub(crate) fn quote_sharing(
        &mut self,
        q: Q,
        (ty, v): (Option<Val>, Val),
        solved_except: Option<&[MetaId]>,
    ) -> TmId {
        let (plain, state) = Default::default();
        let whole = self.force(v).v;
        let formers = !matches!(self.m.view(whole), View::Pi(..) | View::RecTy(..));
        let sharing = Sharing {
            formers,
            plain,
            state,
        };
        let how = How {
            sharing: Some(&sharing),
            solved_except,
            ..Unfolding::Nothing.into()
        };
        let t = self.quote_at_how(q, &ty.map_or(At::Unknown, At::Type), v, how);
        let at = sharing.state.into_inner().bound;
        if at.is_empty() {
            return t;
        }
        let (levels, bound, ways, written) = Default::default();
        let mut binding = Binding {
            at,
            base: q.lvl,
            levels,
            out: 0,
            bound,
            way: 0,
            ways,
            written,
        };
        binding.go(self, t)
    }

    fn typed_by_itself(&self, v: Val) -> bool {
        !matches!(v.tag(), Tag::Con | Tag::Rec | Tag::Lam)
            && !matches!(
                self.m.kind_of(v),
                Some(Kind::ExtLam | Kind::InS | Kind::VIn | Kind::Box | Kind::PathCon)
            )
    }

    /// How many nodes `t` has as a tree.
    fn size(&mut self, t: TmId, known: &mut Map<TmId, u64>) -> u64 {
        if let Some(&n) = known.get(&t) {
            return n;
        }
        self.m.deeper();
        let parts = self.ts.children(t).into_iter();
        let n = parts.fold(1u64, |n, it| n.saturating_add(self.size(it, known)));
        known.insert(t, n);
        n
    }

    fn mentions(&mut self, t: TmId, depth: u32, known: &Map<TmId, Levels>) -> Vec<u64> {
        let (mut work, mut seen) = (vec![(t, 0)], antt_values::Set::default());
        let mut found = vec![0u64; depth as usize / 64 + 1];
        while let Some((t, under)) = work.pop() {
            match (known.get(&t), self.ts.get(t)) {
                _ if !seen.insert((t, under)) => {}
                (Some(known), _) => found
                    .iter_mut()
                    .zip(known.iter())
                    .for_each(|(a, b)| *a |= b),
                (_, Tm::Var(Ix(i))) if i < under => {}
                (_, Tm::Var(Ix(i))) => {
                    let level = depth - 1 - (i - under);
                    found[level as usize / 64] |= 1 << (level % 64);
                }
                _ => self.ts.push_children_under(t, under, &mut work),
            }
            self.step();
        }
        // (what is known of a part may hold binders of `t` itself)
        found[depth as usize / 64] &= (1 << (depth % 64)) - 1;
        found
    }

    /// One position: its term is read unless what was read before serves.
    #[inline(never)]
    pub(super) fn at_a_position(
        &mut self,
        q: Q,
        at: &At<'_>,
        v: Val,
        unf: How<'_>,
        all: &Sharing,
    ) -> TmId {
        let w = self.read_through(v, unf).v;
        if w.tag() <= Tag::Lit || w.tag() == Tag::Var {
            return self.quote_at_how(
                q,
                at,
                w,
                How {
                    sharing: None,
                    ..unf
                },
            );
        }
        let itself = self.typed_by_itself(w);
        let mut place = if itself { None } else { self.type_at(at) };
        // (a constructor of a data type with no parameter, level or index has one type)
        if let (None, View::Con(c, _)) = (place, self.m.view(w))
            && let (d, data, con, _) = self.m.con_of(c)
            && data.params.len() + data.levels as usize + con.indices.len() == 0
        {
            place = Some(self.m.data_value(d, con.sort, Lenv::NONE, &[]));
        }
        let face = self.face.0;
        let number = {
            let state = &mut *all.state.borrow_mut();
            state.counts[0] += 1;
            let same = state.frames.last().filter(|above| above.face == face);
            let same_face_from = same.map_or(state.frames.len(), |it| it.same_face_from);
            let (number, depth, wants, needs) = (state.counts[0], q.lvl, Vec::new(), Vec::new());
            state.frames.push(Entered {
                number,
                depth,
                face,
                same_face_from,
                wants,
                needs,
            });
            number
        };
        let served = self.met_before(q, (w, place, itself), all);
        let here = place.map_or(*at, At::Type);
        let t = served.unwrap_or_else(|| {
            self.quote_at_how(
                q,
                &here,
                w,
                How {
                    in_position: true,
                    ..unf
                },
            )
        });
        let place = place.or_else(|| served.is_none().then(|| self.lazy_type(at)).flatten());
        let state = &mut *all.state.borrow_mut();
        let frame = state.frames.pop().expect("pushed above");
        needs_too(state, &frame.needs);
        if !frame.wants.is_empty() {
            state
                .bound
                .entry((t, q.lvl))
                .or_default()
                .extend(frame.wants);
        }
        if served.is_none() {
            state.counts[1] += 1;
            if self.size(t, &mut state.sizes) >= LEAST {
                let mentions = self.mentions(t, q.lvl, &state.mentioned);
