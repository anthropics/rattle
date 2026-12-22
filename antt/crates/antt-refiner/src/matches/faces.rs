















                            el.compare(site.clone(), Some(ty), a, b, false)?
                            return Err(el.late_at(site, Ok(Problem::Pair(pair)), why));
                        if let Compared::Differs(why) =
                        let pair = Pair::at(site.cx, Some(ty), a, b);
                        return Err(no);
                        {
                        }
                    (self.matches.seen.own).insert(b, antt_values::At { tm, cx });
                    Finding::from(self.short(failed)),
                    for (site, [ty, a, b]) in all.into_iter().filter(|_| when == When::Last) {
                    if when == When::Last && !el.matches.case_left_open && el.still_stands(id) {
                    let cx = self.origin(b).cx.k;
                    let tm = self.m.zonk(cx, tm);
                    let tm = self.seen_through(tm);
                    Ok(out)
                    Until::Solved(On::Blank(id)),
                    }
                    }
                && !self.has_failed(b)
                && let Some(tm) = self.behind(b)
                && self.matches.owed.contains(&b)
                (c, fields, false)
                );
                _ = self.outside::<()>(Err(no));
                _ => break FaceKind::Hypothesis,
                any = true;
                asked: Asked::new(Rule::Face, Premise::Conversion),
                faces.push((face, m.app(value, Val::STAR).into()));
                if !self.matches.seen.own.contains_key(&b) {
                if self.el.sketch && self.differ_behind([found, demanded], goal) =>
                let (no, until) = (
                let face = if alone { boundary.get(k) } else { m.clause(s) };
                let failed = Failed::new(why, Label::empty(Form::LocalElim), at, self.cx);
                let go = move |el: &mut El, when| {
                let last = self.el.wait(cx, ty, at, until, Speaks::Refuses, go);
                let own = *seen.own.get(&id)?;
                let value = m.subst(boundary.get(k + 1), s);
                meta,
                Node::App(f, _) => end = f,
                Node::Con(c, _) | Node::PathCon(c, _) => break FaceKind::Neighbor(c),
                Node::FCoe(_) => break FaceKind::Coercion,
                Node::HCom(..) => break FaceKind::Composite,
                self.el.matches.faces_wait.push((meta, id, no.clone()));
                self.outside(last)?;
                Some(*(seen.placed.entry(t)).or_insert_with(|| m.in_place_of(t, own)))
                under: Some(on),
                values: vec![Typed { value, ty }],
                Waited::Differs
                Waited::Stands
                }
                };
            .chain(std::iter::repeat(Val::INTERVAL.into()));
            .collect();
            .filter(|_| !self.matches.case_left_open)
            .find(own);
            .iter()
            .iter()
            .iter()
            .map(|(&value, ty)| Typed { value, ty })
            .map(|it| it.2.clone())
            .map(|it| it.ty)
            .zip(types)
            [goal, found, demanded],
            _ => (!m.terms.hole(t)).then_some(t),
            _ => return None,
            Err(no) => {
            false => Err(no),
            false => ValueHead::Con { con, fields },
            for s in clauses {
            if let On::Blank(b) = on
            if let Some(why @ Why::WaitsOn { meta, .. }) = why.into_iter().next() {
            let (why, all): (Vec<_>, Vec<_>) = self.faces.waits.drain(..).unzip();
            let alone = clauses.len() == 1;
            let clauses = m.clauses(boundary.get(k));
            let t = self.el.m.shared_again(t, self.cx.depth());
            let t = self.el.quote(self.cx, v);
            let t = self.el.seen_through(t);
            let why = Why::WaitsOn {
            match terms.node(end) {
            Node::Blank(id) => {
            Node::Con(c, fields) if f == tm && matches!(self.el.m.view(head), View::Con(..)) => {
            Node::PathCon(c, _) if f != tm => (c, applied.get(self.el.m.params(ty).len()..)?, true),
            None => compare(el, pair.clone()),
            Ok(_) => Waited::Owed,
            Ok(Compared::Differs(_)) => Waited::Differs,
            Ok(Compared::Waits)
            return None;
            return Ok(());
            return t;
            return Waited::Stands;
            self.el.eval(self.cx, t)
            self.el.matches.owed.push(id);
            self.faces.closed = made;
            self.faces.waits.push((why, pair));
            self.matches.seen = Seen::default();
            self.matches.seen.since = since;
            Site::new(self.cx, at, Late::Boundary),
            Some(it) => el.solving_since(it, |el| compare(el, pair.clone())),
            true => Ok(()),
            true => ValueHead::PathCon { con, fields },
            {
            {
            |el: &mut El, (site, [ty, a, b]): Owed| el.compare(site, Some(ty), a, b, false);
            |it: &&(On, BlankId, Finding)| !self.born_before(mark, it.0) && self.still_stands(it.1);
            }
            }
            }
            }
            }
            }
            }
            }
            };
        (its.data == d && its.fields as usize <= args.len()).then_some(())?;
        );
        // (it is applied, so it states its type)
        // (what may go into no term decides nothing outside)
        el.matches.case_left_open |= open && !el.in_a_row(self.cx);
        else {
        for k in (0..boundary.len()).step_by(2) {
        for on in open {
        if !any {
        if !open {
        if let Node::Blank(id) = self.el.m.node(out.tm) {
        if let Some(meta) = outside {
        if self.matches.seen.since != since {
        let (closed, made) = (self.faces.closed, el.mark().blanks);
        let (con, args, path) = match self.el.m.node(f) {
        let (cx, ty) = (self.among(above.0), self.value_of(ty));
        let (e, dims) = (self.amb(e.val), self.dims(dims));
        let (el, now) = (&mut *self.el, self.faces.began);
        let (f, applied) = antt_values::data::spine(self.el.m.terms, tm);
        let (family, boundary) = (m.family(ty, dims).into(), m.boundary(ty, dims));
        let (mut open, mut any) = (Vec::new(), false);
        let (tm, depth) = self.text_written_out(v)?;
        let (ty, dims) = (self.amb(ty.val), self.dims(dims));
        let (value, ty) = (demanded, goal);
        let [a, b] = sides.map(|v| {
        let [found, demanded, goal] = [found, demanded, goal].map(|v| self.amb(v.val));
        let all = &self.matches.faces_wait;
        let all = Vec::from_iter(args.iter().map(|&t| self.written_at(t, depth)));
        let at = case.map_or(at, |it| el.tree.at(it.body));
        let began = now.filter(|_| whole);
        let case = (self.text.clauses.iter()).find(|it| outside.is_some() && it.at == at);
        let compare =
        let compared = match began {
        let dims = self.el.m.mk_tuple(dims);
        let dims = Vec::from_iter(dims.iter().map(|r| self.amb(r.val)));
        let failed = self.matches.owed.iter().filter(|&&b| self.has_failed(b));
        let fields = all
        let found = all[all.partition_point(|it| it.1.0 < mark.blanks)..]
        let free = |&b: &BlankId| el.is_open(b) && el.role(b) == Role::Free;
        let its = self.el.m.con_ref(con);
        let kind = |&[_, mut end]: &[antt_values::Tm; 2]| loop {
        let left_open = |it| since(it).any(|b| !el.born_before(it, On::Blank(b)));
        let m = &mut *self.el.m;
        let mut faces = Vec::new();
        let mut waits = self.still_waiting(mark).into_iter().flat_map(|it| it.3);
        let older = |&on: &On| began.is_some_and(|it| el.born_before(it, on));
        let open = now.is_some_and(left_open) || el.matches.case_left_open;
        let out = self.el.stood_for(cx, ty, at, whole, self.faces.owed.take());
        let outside = [meta].into_iter().chain(self.drive.behind).find(older);
        let own =
        let pair = (
        let seen = &mut self.matches.seen;
        let since = (self.m.moves(), failed.count());
        let since = |it: Mark| (it.blanks.max(closed)..made).map(BlankId).filter(free);
        let Some(meta) = self.drive.waited.filter(|_| self.goes_on_as_a_sketch()) else {
        let Some(no) = found
        let terms = self.el.m.terms;
        let ty = m.force(ty);
        let typed = self.fields_at(con, ty, &super::vals(&all[..its.fields as usize]));
        let types = typed
        let View::Data(d, ..) = self.el.m.view(ty) else {
        let whole = !el.sketch && el.matches.left_open.is_none() && !open;
        let whole = crate::Out::term(self.emit(whole, cx.depth()));
        let whole = self.node(super::tm::E::The(ty, whole));
        match compared {
        match self.now.around > 0 && waits.any(|on| self.born_before(mark, on)) {
        Ok(ExtAt { family, faces })
        Ok(self.el.m.ext_app(e, dims, Val::NONE).into())
        Ok(self.here_tm(out.tm, out.val))
        self.all_open(t, &mut open);
        self.con_decl(c).boundary.iter().map(kind).collect()
        self.el.m.parts(dims)
        self.faces.of_a_call.then_some(())?;
        self.go_on();
        self.going()?;
        self.going()?;
        self.going()?;
        self.is_open(b) && self.waits_for(b).is_none_or(|it| !it.is_empty())
        self.m.deeper();
        self.m.rewrite(t, &mut |m, t, _| match m.node(t) {
        Some(match path {
        unify::ask(self.el, Pair::at(self.cx, Some(goal), a, b)) == unify::Asked::No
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
        })
        });
        };
        };
        };
        };
        };
        };
    /// 11.8, 2).
    /// A constructor as a call writes it, with the text of its fields: on a face the value does not show a path constructor (matches
    /// A row for each disjunct of each face.
    /// A second look, with each stand-in at its own term: a clash there stands under every filling.
    /// A stand-in over Γ and the binders above, which `whole` solves once the owed checks have held.
    /// At a case's end: a face in it waits for a blank of the case, which only a call around may still decide.
    /// at which a local form began: its faces solve nothing older, unless a case was left open
    /// In a local form, beside a hole, or after a clause that was left open, the comparison goes to the unifier.
    /// in which the checks that are owed at the node in hand wait
    /// its cases have left none of the blanks below this number open
    /// of their texts, under these faces
    /// The kinds of a constructor's declared faces.
    /// The term with what stands behind each stand-in for a subtree whose faces are still owed.
    /// the values in hand are a call's arguments
    /// those of the checks that wait for something older
    closed: u32,
    fn differ_behind(&mut self, sides: [Val; 2], goal: Val) -> bool {
    fn dims(&mut self, dims: &[V]) -> Run<'h> {
    fn still_stands(&self, b: BlankId) -> bool {
    own: Map<BlankId, antt_values::At>,
    placed: Map<Tm, Tm>,
    pub began: Option<Mark>,
    pub components: Map<(u32, Name, Subst), V>,
    pub fn as_written(&mut self, v: V, head: Val, ty: Val) -> Option<ValueHead<K>> {
    pub fn at_dims(&mut self, e: V, dims: &[V]) -> Ask<V> {
    pub fn ext_at(&mut self, ty: V, dims: &[V]) -> Ask<ExtAt<K>> {
    pub fn face_check_waits(&mut self, on: Val, found: V, demanded: V, goal: V, at: At) -> Waited {
    pub fn face_kinds(&mut self, c: ConId) -> Vec<FaceKind<K>> {
    pub fn no_face_waits(&mut self, mark: Mark) -> Res {
    pub fn stands_for(&mut self, whole: T, ty: T, above: (&[X], &Trail<K>), at: At) -> Ask<T> {
    pub of_a_call: bool,
    pub owed: Option<crate::wait::Run>,
    pub waits: Vec<(Why<K>, Owed)>,
    pub(crate) fn seen_through(&mut self, t: Tm) -> Tm {
    since: (u32, usize),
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
#[derive(Default)]
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Faces and dimensions (matches §14, §16.6).
/// The stand-ins that have been seen through since a blank last moved or a face failed: the term of each, and of each of their nodes.
/// Where a comparison is asked, its type and its sides.
impl El<'_, '_> {
impl<'h> Judge<'_, '_, 'h> {
pub struct Seen {
pub struct State {
type Owed = (Site, [Val; 3]);
use antt_matches::sem::*;
use antt_matches::state::{Label, Trail};
use antt_matches::text::Form;
use antt_matches::why::{Failed, Why};
use antt_tree::{Finding, Place as At};
use antt_values::hash::Map;
use antt_values::{BlankId, ConId, Name, Node, Run, Subst, Tm, Val, View};
use crate::unify::{self, Compared, Pair, Problem};
use crate::wait::{Late, Mark, On, Role, Site, Speaks, Until, When};
use crate::{El, Res};
use super::{Judge, K, T, V, X};
}
}
}
}
