// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The typing rules: introductions are checked, eliminations inferred. A text is taken to be of the grammar of raw terms: a place
//! for a dimension or a cofibration holds one, and a reference has its levels; where it is not, the code may panic.
//!
//! A premise under a hypothesis runs once for each clause that can hold, with its solution put into all that is in hand.

use crate::bitset::BitSet;
use crate::cof::Subst;
use crate::cube::FIELDS;
use crate::globals::{DataId, Extension, RecId};
use crate::hash::Set;
use crate::level::MAX_WRITTEN;
use crate::limit::{No, Res, want};
use crate::machine::Machine;
use crate::term::{self, Binder, Labels, Level, Name, Node, Tm};
use crate::value::*;
use crate::{scope, view};

/// A context. Its entries lie on a stack: to extend a context ends every longer one that was made from it.
#[derive(Clone, Copy)]
struct Cx {
    /// the values; level parameters stand for themselves
    env: Env,
    /// of the types and values of its entries, as they were bound
    flags: u64,
    /// names the hypotheses that were put into it, which left the entries below `changed` as they were
    faces: Val,
    changed: usize,
}

/// A variable's type, and a word that names the context up to it as it was bound.
#[derive(Clone, Copy)]
pub struct Entry {
    ty: Val,
    name: Val,
}

/// What tells the premise that a refusal comes of from the others of its rule, for words.
#[derive(Clone, Copy)]
pub struct RefusedBy {
    /// of an application: how many arguments lie behind the part that is refused; of a λ: how many stand over it
    pub behind: u32,
    /// the face of a tube or side that differs from the cap, and `Tm(0)`; or the later and the earlier of two that overlap
    pub faces: [Tm; 2],
    /// a pretype that stands for a term, and its depth
    pub pretype: Option<(Tm, u32)>,
    /// the premise is one of the type that the text carries
    pub carried: bool,
    /// of a λ under `behind` others: the domain that asks for another binder
    pub domain: Val,
    /// two parts of a system of types, by their numbers, whose sorts differ: each a level, or none for a pretype
    pub sorts: Option<[(usize, Option<Level>); 2]>,
    /// the line of a formal coercion at a new dimension, and where it begins
    line: [Val; 2],
    /// the depth at which the two sides were compared, and their type if they are no types
    pub compared: (u32, Val),
    /// the type at which a constructor has other indices
    pub at: Val,
}

impl RefusedBy {
    pub(crate) const NOTHING: RefusedBy = RefusedBy {
        behind: 0,
        faces: [Tm(0); 2],
        pretype: None,
        carried: false,
        domain: Val::NONE,
        sorts: None,
        line: [Val::NONE; 2],
        compared: (0, Val::NONE),
        at: Val::NONE,
    };
}

/// What stands where a type stands: a type in a universe, a pretype, or one of 𝕀, 𝔽 and [φ].
#[derive(Clone, Copy, PartialEq)]
enum Sort {
    Kan(Level),
    Pre,
    Binder,
}

/// A judgment on a smaller text is not remembered.
const WORTH: u8 = 6;
/// One that has cost so much is found again until the task ends.
const DEAR: u64 = 1 << 14;
const MISMATCH: &str = "TypeMismatch";
const BOUNDARY: &str = "BoundaryMismatch";
const NO_TYPE: No = No("ExpectedType");

/// For each entry of a telescope, whether a later one names it, or a text after them. `free`: the variables of a text.
pub(crate) fn named_later(
    tele: &[Tm],
    after: &[Tm],
    mut free: impl FnMut(Tm) -> BitSet,
) -> Vec<bool> {
    let mut named = vec![false; tele.len()];
    let after = after.iter().map(|t| (tele.len(), t));
    for (k, &t) in tele.iter().enumerate().chain(after) {
        (free(t).iter().take_while(|&x| x < k)).for_each(|x| named[k - 1 - x] = true);
    }
    named
}

/// The binder that a Π's domain asks of a λ.
pub(crate) fn binder_for(terms: &term::Terms, dom: Tm) -> Binder {
    match terms.node(dom) {
        Node::Interval => Binder::Dim,
        Node::CofSort => Binder::Cof,
        Node::PrfSort(phi) => Binder::Proof(phi),
        _ => Binder::Term,
    }
}

const EMPTY: Cx = Cx {
    env: Env {
        top: 0,
        lv: Lenv::NONE,
    },
    flags: 0,
    faces: Val::NONE,
    changed: usize::MAX,
};

impl<'h> Machine<'h> {
    /// The rule in a context of the elaborator's, of which only what differs from the last one is laid.
    fn laid_in<T>(&mut self, cx: scope::Cx, rule: impl FnOnce(&mut Self, Cx) -> Res<T>) -> Res<T> {
        let [env, tys] = std::mem::replace(&mut self.checked_in, [Val::NONE; 2]);
        (self.refused, self.refused_at) = ((Tm(0), cx.depth, [Val::NONE; 2]), (0, Val::NONE));
        self.refused_within.clear();
        self.refused_after.clear();
        self.refused_by = RefusedBy::NOTHING;
        let same = [(env, cx.env.list), (tys, cx.tys)].map(|(a, b)| self.count(self.common(a, b)));
        let from = same[0].min(same[1]);
        let mut inner = Cx {
            env: Env {
                top: from as usize,
                lv: cx.env.lv,
            },
            flags: (self.cut(env, from).flags()) | self.cut(tys, from).flags(),
            ..EMPTY
        };
        let [values, types] = [cx.env.list, cx.tys].map(|it| self.entries_from(it, from));
        for (v, ty) in values.into_iter().zip(types) {
            let proof = self.kind_of(ty) == Some(Kind::ProofSort);
            inner = self.ck_define(inner, if proof { Val::STAR } else { ty }, v);
        }
        self.slot(usize::MAX).set(cx.env.list.0);
        let (mark, answer) = (self.sp, rule(self, inner));
        self.sp = mark;
        let answer = answer?;
        self.checked_in = [cx.env.list, cx.tys];
        Ok(answer)
    }

    /// The kernel's rules on a term of this context, in which blanks count as constants of their types.
    pub fn check_in(&mut self, cx: scope::Cx, t: Tm, ty: Val) -> Res {
        self.laid_in(cx, |m, cx| m.check(cx, t, ty))
    }

    pub fn infer_in(&mut self, cx: scope::Cx, t: Tm) -> Res<Val> {
        self.laid_in(cx, |m, cx| m.infer(cx, t))
    }

    pub fn sort_in(&mut self, cx: scope::Cx, t: Tm) -> Res<view::Sort> {
        Ok(match self.laid_in(cx, |m, cx| m.ck_sort_of(cx, t))? {
            Sort::Kan(l) => view::Sort::Kan(l),
            Sort::Pre => view::Sort::Pre,
            Sort::Binder => view::Sort::Binder,
        })
    }

    fn ck_define(&mut self, cx: Cx, ty: Val, value: Val) -> Cx {
        self.entries.truncate(cx.env.top);
        let below = self.entries.last().map_or(Val::NONE, |e| e.name);
        let name = self.mk(Kind::Entry, 0, [below, ty, value]);
        let flags = cx.flags | ty.flags() | value.flags();
        self.entries.push(Entry { ty, name });
        self.cp = cx.env.top;
        let env = self.cx_bind(cx.env, value);
        Cx { env, flags, ..cx }
    }

    /// One more variable of this type or binder sort.
    fn ck_assume(&mut self, cx: Cx, ty: Val) -> (Cx, Val) {
        let x = match ty {
            Val::INTERVAL => Val::dim(cx.env.top as u32),
            Val::COF_SORT => Val::cof_var(cx.env.top as u32),
            Val::STAR => ty,
            _ => self.var(cx.env.top, ty),
        };
        (self.ck_define(cx, ty, x), x)
    }

    fn assume_dims(&mut self, cx: Cx, n: u32) -> Cx {
        (0..n).fold(cx, |cx, _| self.ck_assume(cx, Val::INTERVAL).0)
    }

    fn type_of_index(&self, cx: Cx, ix: u32) -> Val {
        self.entries[cx.env.top - 1 - ix as usize].ty
    }

    /// The premise under the hypothesis φ. It reads of the context only what these texts name, each under no more
    /// variables or, if marked, one; and it uses the context that it is handed, not `cx`.
    fn ck_under(
        &mut self,
        cx: Cx,
        phi: Val,
        reads: &[(Tm, bool)],
        mut premise: impl FnMut(&mut Self, Cx, Subst) -> Res,
    ) -> Res {
        let (terms, top, clauses) = (self.terms, cx.env.top, self.clauses(phi));
        let wide = |&(t, bound): &(Tm, bool)| match terms.flags(t) & term::FUZZY {
            0 => 0,
            _ => terms.loose(t) as usize - usize::from(bound),
        };
        let all_from = top - reads.iter().map(wide).max().unwrap_or(0);
        let exact = reads
            .iter()
            .filter(|read| wide(read) == 0 && phi != Val::TOP);
        let exact = exact.flat_map(|&(t, bound)| self.free(t, bound).map(|x| top - 1 - x as usize));
        let mut named = Vec::from_iter(exact.filter(|&k| k < all_from));
        named.sort_unstable();
        named.dedup();
        for s in clauses {
            // the entries that it changes are changed in place, and put back if the premise holds; after a refusal
            // they stay, for `refused_in`
            let mut old = Vec::new();
            self.meter.tick((named.len() + top - all_from) as u64 / 4);
            for k in named.iter().copied().chain(all_from..top) {
                let was = [self.entries[k].ty, Val(self.slot(k).get())];
                if (was[0].flags() | was[1].flags()) & s.dom == 0 {
                    continue;
                }
                let [ty, value] = was.map(|v| self.subst_later(v, s));
                if [ty, value] != was {
                    old.push((k, was));
                    self.entries[k].ty = ty;
                    self.slot(k).set(value.0);
                }
            }
            let mut inner = cx;
            inner.env.lv = self.subst_lv(cx.env.lv, s);
            if let Some(&(first, _)) = old.first() {
                inner.faces = self.mk(Kind::Entry, 1, [cx.faces, s.word, Val::nat(top as u64)]);
                inner.changed = first.min(cx.changed);
            }
            let root = Val(self.slot(usize::MAX).get());
            let moved = self.subst(root, s);
            self.slot(usize::MAX).set(moved.0);
            premise(self, inner, s)?;
            self.slot(usize::MAX).set(root.0);
            for (k, [ty, value]) in old {
                self.entries[k].ty = ty;
                self.slot(k).set(value.0);
            }
        }
        Ok(())
    }

    /// The premise under the hypothesis that is written φ.
    fn under_text(
        &mut self,
        cx: Cx,
        phi: Tm,
        reads: &[(Tm, bool)],
        premise: impl FnMut(&mut Self, Cx, Subst) -> Res,
    ) -> Res {
        let phi = self.atomic(cx.env, phi);
        self.ck_under(cx, phi, reads, premise)
    }

    /// The premise for every two rows, where the faces in their first places both hold. It reads the rows' other
    /// places, of which the second is `bound` or not, and `more`.
    fn overlaps<const N: usize>(
        &mut self,
        cx: Cx,
        rows: &[[Tm; N]],
        (bound, more): (bool, Tm),
        mut premise: impl FnMut(&mut Self, Cx, Subst, [Tm; N], [Tm; N]) -> Res,
    ) -> Res {
        let faces = Vec::from_iter(rows.iter().map(|row| self.atomic(cx.env, row[0])));
        for k in 0..rows.len() {
            for j in 0..k {
                self.tick();
                let both = self.cof_and(faces[k], faces[j]);
                let [a, b] =
                    [k, j].map(|k| [(rows[k][1], bound), (rows[k][N - 1], bound && N == 2)]);
                let reads = [a[0], a[1], b[0], b[1], (more, false)];
                let held = self.ck_under(cx, both, &reads, |m, cx, s| {
                    premise(m, cx, s, rows[k], rows[j])
                });
                self.notes(held, |it| it.faces = [rows[k][0], rows[j][0]])?;
            }
        }
        Ok(())
    }

    /// The line that is part `body` of the form `t`, with its name where values are read.
    fn line_of_form(&mut self, cx: Cx, t: Tm, body: Tm) -> Val {
        match self.names_lines {
            true => self.line_of(cx.env, t, body),
            false => self.line(cx.env, body),
        }
    }

    /// The value of a text that stands under one more variable.
    fn eval_at(&mut self, cx: Cx, t: Tm, x: Val) -> Val {
        let line = self.line(cx.env, t);
        self.app(line, x)
    }

    fn agrees(&mut self, cx: Cx, [ty, a, b]: [Val; 3], kind: &'static str) -> Res {
        let held = want(self.conv(cx.env.top, ty, a, b), kind);
        held.inspect_err(|_| (self.refused.2, self.refused_at) = ([a, b], (cx.env.top as u32, ty)))
    }

    /// If the refusal comes up here, and no text further in is blamed for it.
    #[inline(always)]
    fn notes<T>(&mut self, answer: Res<T>, note: impl FnOnce(&mut RefusedBy)) -> Res<T> {
        if answer.is_err() && self.refused.0 == Tm(0) {
            note(&mut self.refused_by);
        }
        answer
    }

    /// If the refusal has come out of `t`, which stands behind these texts. (Dimensions and faces of a form do not count.)
    #[inline(always)]
    fn stands_behind<'t, T>(
        &mut self,
        before: impl IntoIterator<Item = &'t Tm>,
        t: Tm,
        answer: Res<T>,
    ) -> Res<T> {
        if answer.is_err() {
            let equal = before.into_iter().filter(|it| **it == t);
            (self.refused_after).push((self.refused_within.len(), equal.count()));
        }
        answer
    }

    /// `check` of a text that stands behind these.
    #[inline(always)]
    fn check_behind<'t>(
        &mut self,
        before: impl IntoIterator<Item = &'t Tm>,
        cx: Cx,
        t: Tm,
        ty: Val,
    ) -> Res {
        let fits = self.check(cx, t, ty);
        self.stands_behind(before, t, fits)
    }

    pub fn refused_by(&self) -> RefusedBy {
        RefusedBy {
            compared: self.refused_at,
            ..self.refused_by
        }
    }

    /// Of a constructor that was refused for its indices: the first that differs, by its number, as it is built and as it is asked.
    pub fn index_that_differs(&mut self) -> Option<(usize, [Val; 2])> {
        let (ty, mark) = (self.refused_by.at.some()?, self.sp);
        let (data, parts) = (self.data(DataId(self.aux(ty))), self.parts(ty));
        let tele = &data.sorts[parts.get(1).as_nat()? as usize].indices;
        let [built, asked] = self.refused.2.map(|it| self.parts(it));
        let differs = (0..tele.len()).find(|&k| {
            let params = parts.from(2).to(data.params.len());
            let env = self.frame(Lenv::of(parts.get(0)), params.iter());
            let depth = self.refused.1 as usize;
            let same = self.conv_tele(depth, env, &tele[..=k], built, asked);
            self.sp = mark;
            !same
        });
        differs.map(|k| (k, [built.get(k), asked.get(k)]))
    }

    /// Of a formal coercion that was refused for its parameters: the number of the first that varies.
    pub fn parameter_that_varies(&mut self) -> Option<usize> {
        let ([generic, start], mark) = (self.refused_by.line, self.sp);
        let params = &self.data(DataId(self.aux(generic.some()?))).params;
        let [all, start] = [generic, start].map(|it| self.parts(it));
        (0..params.len()).find(|&k| {
            let env = self.frame(Lenv::of(all.get(0)), []);
            let depth = self.refused.1 as usize + 1;
            let same = self.conv_tele(depth, env, &params[..=k], all.from(2), start.from(2));
            self.sp = mark;
            !same
        })
    }

    /// A refusal shows this type.
    fn shows<T>(&mut self, ty: Val, answer: Res<T>) -> Res<T> {
        answer.inspect_err(|_| self.refused.2[0] = ty)
    }

    /// The context in which what the last refusal shows can be read back, which extends that of the refused text; and that
    /// text's type, if it is no type.
    pub fn refused_in(&mut self) -> (scope::Cx, Val) {
        let depth = self.refused.1.max(self.refused_at.0) as usize;
        let types = Vec::from_iter(self.entries[..depth].iter().map(|it| it.ty));
        let empty = scope::Cx::empty(Lenv::NONE);
        (
            (types.into_iter()).fold(empty, |cx, ty| self.assume(cx, ty).0),
            self.refused_at.1,
        )
    }

    /// The values of the context that was handed in, under the faces around the last refusal.
    pub fn refused_under(&self) -> Val {
        Val(self.slot(usize::MAX).get())
    }

    /// The first text at which a refusal comes up is the one that is refused.
    #[inline(always)]
    fn blames<T>(&mut self, cx: Cx, t: Tm, ty: Val, answer: Res<T>) -> Res<T> {
        if answer.is_err() {
            self.refused_within.push((t, cx.env.top as u32));
        }
        if answer.is_err() && self.refused.0 == Tm(0) {
            (self.refused.0, self.refused.1) = (t, cx.env.top as u32);
            self.refused.2[0] = self.refused.2[0].some().unwrap_or(ty);
        }
        answer
    }

    fn agree(&mut self, cx: Cx, ty: Val, a: Tm, b: Tm) -> Res {
        let (a, b) = (self.eval(cx.env, a), self.eval(cx.env, b));
        self.agrees(cx, [ty, a, b], BOUNDARY)
    }

    /// The judgment on `t` in this context, as an object whose cell keeps the answer. It is named by the context up to the
    /// innermost variable that the text may name, the hypotheses if they changed an entry there, the expected type or a
    /// mark of the mode, and the symbols that hold if the text reads them.
    fn asked(&mut self, cx: Cx, t: Tm, mode: Val) -> Val {
        let (name, faces) = match self.terms.mask(t) {
            0 => (Val::NONE, Val::NONE),
            mask => {
                let last = cx.env.top - 1 - mask.trailing_zeros() as usize;
                (
                    self.entries[last].name,
                    if last < cx.changed {
                        Val::NONE
                    } else {
                        cx.faces
                    },
                )
            }
        };
        let held = Self::trim(cx.env.lv, self.terms.flags(t)).word();
        self.mk(Kind::Asked, t.0, [name, faces, mode, held])
    }

    /// The cell of this judgment. In a tactic's task, an answer found while two elements of an empty type count as equal has its own cell,
    /// so that a check by spelling doesn't take it.
    fn apart(&mut self, asked: Val) -> Val {
        let with_eta = self.by_identity && !self.reads_empty_types && self.has_met_an_empty_type();
        if !with_eta || self.cell(asked) != Val::NONE {
            return asked;
        }
        let [a, b, c, d] = [0, 1, 2, 3].map(|k| self.part(asked, k));
        self.mk(Kind::Asked, self.aux(asked), [a, b, c, d, Val::STAR])
    }

    /// The rule's answer, once for each judgment.
    #[inline(always)]
    fn once(
        &mut self,
        cx: Cx,
        t: Tm,
        mode: Val,
        rule: impl FnOnce(&mut Self) -> Res<Val>,
    ) -> Res<Val> {
        self.tick();
        if self.terms.weight(t) < WORTH {
            let answer = rule(self);
            return self.blames(cx, t, mode, answer);
        }
        let spelled = self.asked(cx, t, mode);
        let mut asked = self.apart(spelled);
        if self.cell(asked) == Val::NONE {
            let before = self.meter.spent();
            let answer = rule(self);
            let answer = self.blames(cx, t, mode, answer)?;
            asked = self.apart(spelled);
            self.set_cell(asked, answer);
            if self.meter.spent() >= before + DEAR {
                self.keep(asked);
            }
        }
        Ok(self.cell(asked))
    }

    /// The level of the types so far (`Some(None)`: there is none yet) with one more. `None`: one of them is no Kan type.
    fn with_level(&mut self, so_far: Option<Option<Level>>, more: Sort) -> Option<Option<Level>> {
        match (so_far?, more) {
            (None, Sort::Kan(l)) => Some(Some(l)),
            (Some(k), Sort::Kan(l)) => Some(Some(self.terms.build(&mut self.pen).level_max(k, l))),
            _ => None,
        }
    }

    fn ck_sort_of(&mut self, cx: Cx, t: Tm) -> Res<Sort> {
        self.meter.probe();
        let form = |m: &mut Self| match m.sort_of_form(cx, t)? {
            Sort::Kan(l) => Ok(m.universe_at(l)),
            _ => Ok(Val::STAR),
        };
        let answer = match self.terms.node(t) {
            Node::Interval | Node::CofSort | Node::PrfSort(_) => return Ok(Sort::Binder),
            Node::Moved(inner, at) => {
                let t = self.instantiate(inner, at);
                return self.ck_sort_of(cx, t);
            }
            Node::Pi(..) | Node::Sub(..) | Node::Sys(_) | Node::Let(..) => {
                self.once(cx, t, Val::STAR, form)?
            }
            _ => {
                let ty = self.infer(cx, t)?;
                self.former(ty)
            }
        };
        match answer.as_imm() {
            Some((Imm::Type, l)) => Ok(Sort::Kan(self.solved_level(Level(l)))),
            Some((Imm::Star, _)) => Ok(Sort::Pre),
            _ => self.blames(cx, t, answer, Err(NO_TYPE)),
        }
    }

    fn sort_of_form(&mut self, cx: Cx, t: Tm) -> Res<Sort> {
        match self.terms.node(t) {
            Node::Pi(a, b) => {
                if let Node::PrfSort(phi) = self.terms.node(a) {
                    self.under_text(cx, phi, &[(b, true)], |m, cx, _| {
                        let (cx, _) = m.ck_assume(cx, Val::STAR);
                        m.type_or_pretype(cx, b).map(drop)
                    })?;
                    return Ok(Sort::Pre);
                }
                // down the telescope, as far as a hypothesis or a closed rest
                let (mut cx, mut t, mut level) = (cx, t, Some(None));
                while let Node::Pi(a, b) = self.terms.node(t)
                    && !matches!(self.terms.node(a), Node::PrfSort(_))
                {
                    let dom = self.ck_sort_of(cx, a)?;
                    level = self.with_level(level, dom);
                    let a = self.eval(cx.env, a);
                    (cx, t) = (self.ck_assume(cx, a).0, b);
                    if self.terms.loose(t) == 0 {
                        break;
                    }
                }
                let cod = self.type_or_pretype(cx, t)?;
                Ok(self
                    .with_level(level, cod)
                    .flatten()
                    .map_or(Sort::Pre, Sort::Kan))
            }
            Node::Sub(a, phi, u) => {
                self.type_or_pretype(cx, a)?;
                self.under_text(cx, phi, &[(t, false)], |m, cx, _| {
                    let of = m.eval(cx.env, a);
                    m.check_behind([&a], cx, u, of)
                })?;
                Ok(Sort::Pre)
            }
            Node::Let(a, x, body) => {
                let cx = self.let_bound(cx, a, x)?;
                self.type_or_pretype(cx, body)
            }
            Node::Sys(faces) => {
                self.covered(cx, faces)?;
                let mut sort = None;
                let told = |(k, it)| (k, if let Sort::Kan(l) = it { Some(l) } else { None });
                for (k, &[phi, a]) in faces.iter().enumerate() {
                    let mut own = None;
                    self.under_text(cx, phi, &[(a, false)], |m, cx, _| {
                        let this = m.type_or_pretype(cx, a);
                        let this = m.stands_behind(faces[..k].iter().map(|it| &it[1]), a, this)?;
                        let first = *own.get_or_insert(this);
                        let one = want(first == this, NO_TYPE.0);
                        m.notes(one, |it| it.sorts = Some([(k, first), (k, this)].map(told)))
                    })?;
                    for &[psi, b] in &faces[..k] {
                        self.tick();
                        let both = [phi, psi].map(|t| self.atomic(cx.env, t));
                        let both = self.cof_and(both[0], both[1]);
                        let held =
                            self.ck_under(cx, both, &[(a, false), (b, false)], |m, cx, _| {
                                let (a, b) = (m.eval(cx.env, a), m.eval(cx.env, b));
                                m.agrees(cx, [Val::NONE, a, b], BOUNDARY)
                            });
                        self.notes(held, |it| it.faces = [phi, psi])?;
                    }
                    if let (Some(first @ (_, its)), Some(own)) = (sort, own) {
                        let one = want(own == its, NO_TYPE.0);
                        self.notes(one, |it| it.sorts = Some([first, (k, own)].map(told)))?;
                    }
                    sort = sort.or(own.map(|it| (k, it)));
                }
                Ok(sort.expect("a face that holds has a clause").1)
            }
            _ => unreachable!(),
        }
    }

    fn type_or_pretype(&mut self, cx: Cx, t: Tm) -> Res<Sort> {
        let sort = self.ck_sort_of(cx, t)?;
        self.blames(
            cx,
            t,
            Val::STAR,
            want(sort != Sort::Binder, NO_TYPE.0).map(|()| sort),
        )
    }

    fn kan_type(&mut self, cx: Cx, t: Tm) -> Res<Level> {
        match self.ck_sort_of(cx, t)? {
            Sort::Kan(l) => Ok(l),
            _ => self.blames(cx, t, Val::STAR, Err(NO_TYPE)),
        }
    }

    /// A Kan type for `coe` or `hcom`; the refusal is `NotKan`.
    fn kan_operand(&mut self, cx: Cx, t: Tm) -> Res {
        match self.kan_type(cx, t) {
            Err(NO_TYPE) => Err(No("NotKan")),
            found => found.map(drop),
        }
    }

    fn let_bound(&mut self, cx: Cx, a: Tm, x: Tm) -> Res<Cx> {
        self.type_or_pretype(cx, a)?;
        let (text, a) = (a, self.eval(cx.env, a));
        self.check_behind([&text], cx, x, a)?;
        let x = self.later(cx.env, x);
        Ok(self.ck_define(cx, a, x))
    }

    /// The closed type of a declared constant, and what it is read under.
    fn constant(&mut self, cx: Cx, t: Tm) -> Option<(Lenv, Tm)> {
        let info = |m: &Self, d| m.data(d).info();
        let (levels, ty) = match self.terms.node(t) {
            Node::Def(d, ls) => (ls, self.type_text(d)),
            Node::Data(d, sort, ls) => (ls, info(self, d).sorts[sort as usize].former_ty),
            Node::Elim(d, sort, ls, ..) => (ls, self.elim_type(d, sort)),
            Node::Record(r, ls) => (ls, self.record(r).derived.get()?.former_ty),
            Node::PathCon(c, ls) => {
                let c = self.con_ref(c);
                (ls, info(self, c.data).cons[c.at as usize].path.as_ref()?.ty)
            }
            _ => return None,
        };
        let held = Self::trim(cx.env.lv, self.terms.flags(t)).held();
        Some((Lenv::new(levels, held), ty))
    }

    /// The levels at which the term names a constant can be written.
    pub fn small_levels(&self, t: Tm) -> Res {
        let all = (self.terms.levels_at(t)).map_or(&[][..], |it| self.terms.levels(it));
        let small = |&l: &Level| self.terms.level_constant(l) <= MAX_WRITTEN;
        want(all.iter().all(small), "LevelTooLarge")
    }

    fn infer(&mut self, cx: Cx, t: Tm) -> Res<Val> {
        self.meter.probe();
        match self.terms.node(t) {
            Node::Var(ix) => {
                let ty = self.type_of_index(cx, ix);
                let term = !matches!(ty, Val::INTERVAL | Val::COF_SORT | Val::STAR);
                self.blames(
                    cx,
                    t,
                    Val::NONE,
                    want(term, "ExpectedDimension").map(|()| ty),
                )
            }
