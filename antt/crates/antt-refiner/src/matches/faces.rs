// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Faces and dimensions (matches §14, §16.6).

use super::{Judge, K, T, V, X};
use crate::unify::{self, Compared, Pair, Problem};
use crate::wait::{Late, Mark, On, Role, Site, Speaks, Until, When};
use crate::{El, Res};
use antt_matches::sem::*;
use antt_matches::state::{Label, Trail};
use antt_matches::text::Form;
use antt_matches::why::{Failed, Why};
use antt_tree::{Finding, Place as At};
use antt_values::hash::Map;
use antt_values::{BlankId, ConId, Name, Node, Run, Subst, Tm, Val, View};

/// Where a comparison is asked, its type and its sides.
type Owed = (Site, [Val; 3]);

#[derive(Default)]
pub struct State {
    /// in which the checks that are owed at the node in hand wait
    pub owed: Option<crate::wait::Run>,
    /// at which a local form began: its faces solve nothing older, unless a case was left open
    pub began: Option<Mark>,
    /// its cases have left none of the blanks below this number open
    closed: u32,
    /// those of the checks that wait for something older
    pub waits: Vec<(Why<K>, Owed)>,
    /// the values in hand are a call's arguments
    pub of_a_call: bool,
    /// of their texts, under these faces
    pub components: Map<(u32, Name, Subst), V>,
}

/// The stand-ins that have been seen through since a blank last moved or a face failed: the term of each, and of each of their nodes.
#[derive(Default)]
pub struct Seen {
    since: (u32, usize),
    own: Map<BlankId, antt_values::At>,
    placed: Map<Tm, Tm>,
}

impl El<'_, '_> {
    fn still_stands(&self, b: BlankId) -> bool {
        self.is_open(b) && self.waits_for(b).is_none_or(|it| !it.is_empty())
    }

    /// At a case's end: a face in it waits for a blank of the case, which only a call around may still decide.
    pub fn no_face_waits(&mut self, mark: Mark) -> Res {
        let own =
            |it: &&(On, BlankId, Finding)| !self.born_before(mark, it.0) && self.still_stands(it.1);
        let all = &self.matches.faces_wait;
        let found = all[all.partition_point(|it| it.1.0 < mark.blanks)..]
            .iter()
            .find(own);
        let Some(no) = found
            .filter(|_| !self.matches.case_left_open)
            .map(|it| it.2.clone())
        else {
            return Ok(());
        };
        let mut waits = self.still_waiting(mark).into_iter().flat_map(|it| it.3);
        match self.now.around > 0 && waits.any(|on| self.born_before(mark, on)) {
            true => Ok(()),
            false => Err(no),
        }
    }

    /// The term with what stands behind each stand-in for a subtree whose faces are still owed.
    pub(crate) fn seen_through(&mut self, t: Tm) -> Tm {
        self.m.deeper();
        let failed = self.matches.owed.iter().filter(|&&b| self.has_failed(b));
        let since = (self.m.moves(), failed.count());
        if self.matches.seen.since != since {
            self.matches.seen = Seen::default();
            self.matches.seen.since = since;
        }
        let (mut open, mut any) = (Vec::new(), false);
        self.all_open(t, &mut open);
        for on in open {
            if let On::Blank(b) = on
                && self.matches.owed.contains(&b)
                && !self.has_failed(b)
                && let Some(tm) = self.behind(b)
            {
                any = true;
                if !self.matches.seen.own.contains_key(&b) {
                    let cx = self.origin(b).cx.k;
                    let tm = self.m.zonk(cx, tm);
                    let tm = self.seen_through(tm);
                    (self.matches.seen.own).insert(b, antt_values::At { tm, cx });
                }
            }
        }
        if !any {
            return t;
        }
        let seen = &mut self.matches.seen;
        self.m.rewrite(t, &mut |m, t, _| match m.node(t) {
            Node::Blank(id) => {
                let own = *seen.own.get(&id)?;
                Some(*(seen.placed.entry(t)).or_insert_with(|| m.in_place_of(t, own)))
            }
            _ => (!m.terms.hole(t)).then_some(t),
        })
    }
}

impl<'h> Judge<'_, '_, 'h> {
    fn dims(&mut self, dims: &[V]) -> Run<'h> {
        let dims = Vec::from_iter(dims.iter().map(|r| self.amb(r.val)));
        let dims = self.el.m.mk_tuple(dims);
        self.el.m.parts(dims)
    }

    pub fn at_dims(&mut self, e: V, dims: &[V]) -> Ask<V> {
        self.going()?;
        let (e, dims) = (self.amb(e.val), self.dims(dims));
        Ok(self.el.m.ext_app(e, dims, Val::NONE).into())
    }

    /// A row for each disjunct of each face.
    pub fn ext_at(&mut self, ty: V, dims: &[V]) -> Ask<ExtAt<K>> {
        self.going()?;
        let (ty, dims) = (self.amb(ty.val), self.dims(dims));
        let m = &mut *self.el.m;
        let ty = m.force(ty);
        let (family, boundary) = (m.family(ty, dims).into(), m.boundary(ty, dims));
        let mut faces = Vec::new();
        for k in (0..boundary.len()).step_by(2) {
            let clauses = m.clauses(boundary.get(k));
            let alone = clauses.len() == 1;
            for s in clauses {
                let face = if alone { boundary.get(k) } else { m.clause(s) };
                let value = m.subst(boundary.get(k + 1), s);
                faces.push((face, m.app(value, Val::STAR).into()));
            }
        }
        Ok(ExtAt { family, faces })
    }

    /// The kinds of a constructor's declared faces.
    pub fn face_kinds(&mut self, c: ConId) -> Vec<FaceKind<K>> {
        let terms = self.el.m.terms;
        let kind = |&[_, mut end]: &[antt_values::Tm; 2]| loop {
            match terms.node(end) {
                Node::App(f, _) => end = f,
                Node::Con(c, _) | Node::PathCon(c, _) => break FaceKind::Neighbor(c),
                Node::HCom(..) => break FaceKind::Composite,
