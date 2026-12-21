// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The findings that are no match's and did not wait, in words.

use super::{Teller, span};
use crate::ast::{Arg, GlobalId, Head, ImplicitBinder, LamBinder, Tm as A, TmRef};
use crate::elab::shows::cubical::Branches;
use crate::elab::shows::error::{self, ElabError, ElabErrorKind as EK};
use crate::elab::shows::kcx::*;
use crate::elab::shows::meta::Undetermined;
use crate::elab::shows::unify::UnifyError;
use crate::elab::shows::{Cx, Elab, KernelRef, ShownMetas, View, view, view_unless_defined};
use crate::matter::boundary_mismatch::ComparedOnAFace as On;
use crate::matter::clauses::{self, UnnamedHypotheses};
use crate::matter::reason::Reason;
use crate::matter::{
    Compared, Matter as M, NamedItem, NotYet, Outstanding, Quoted, ShownTerm, SideIs,
    boundary_mismatch as bm, cannot_infer as ci, constructor_arity as ca,
    depends_on_unadmitted as du, expected_data_type as ed, expected_function_type as ef,
    expected_record as er, expected_type as et, implicit_not_determined as nd,
    implicit_required as ir, internal, kernel_rejected as kr, level_too_large as lt,
    nested_recursion as nr, not_a_signature as ns, not_strictly_positive as sp,
    not_structural as st_, not_yet_supported as ny, numeral_too_large as nt,
    rewrite_needs_path as rp, scope as sc, scrutinee_in_case as si, type_mismatch as tm,
    unsupported as un,
};
use crate::message::Part;
use crate::names;
use crate::scope::GlobalKind;
use crate::span::Span;
use antt_terms::syntax::{Name, RecordId, SortRef, TmId};
use antt_tree::Place;
use antt_tree::finding::parts::{self as p, InACall};
use antt_tree::finding::{self as f, Blank, Finding, Matter, Meets, Meta, Shown, Thing, Why};
use antt_tree::syntax::DeclKind;

type T<'t, 'a, 'g, 'v> = Teller<'t, 'a, 'g, 'v>;

macro_rules! same {
    ($it:expr, $from:ident, $to:ty: $($name:ident),*) => {
        match $it { $(p::$from::$name => <$to>::$name,)* }
    };
}

fn sort(it: p::BinderSort) -> clauses::BinderSort {
    same!(it, BinderSort, clauses::BinderSort: Interval, Cofibrations, Proofs)
}

fn sortless(it: p::Sortless) -> crate::matter::reason::Sortless {
    same!(it, Sortless, crate::matter::reason::Sortless: Pretype, Interval, Cofibrations, Proofs)
}

fn former(it: p::Former) -> clauses::Former {
    same!(it, Former, clauses::Former: Hcom, Com, System, Subtype, ExtensionType, PartialElement)
}

fn not_explicit(it: p::NotExplicit) -> clauses::NotExplicit {
    same!(it, NotExplicit, clauses::NotExplicit: Implicit, Instance, Proofs)
}

pub(super) fn limit(it: f::Limit) -> error::Limit {
    macro_rules! each { ($($n:ident),*) => { match it { $(f::Limit::$n => error::Limit::$n,)* f::Limit::ForAll => error::Limit::Rows } } }
    each!(Steps, Toil, Bytes, Rows, Stack, Ids, Arena, Memory, Body)
}

pub(super) fn meets(it: Meets) -> &'static str {
    match it {
        Meets::LambdasBody => "this λ's body",
        Meets::ClausesBody => "this clause's body",
        Meets::Section => "this section",
        Meets::PathConstructorExpanded => "this path constructor, η-expanded,",
    }
}

/// Where the one type that is shown stands among the refusal's sides.
#[derive(Clone, Copy)]
enum As {
    Neither,
    Expected,
    Actual,
}

/// One of two types.
#[derive(Clone, Copy, PartialEq)]
enum Which {
    Expected,
    Actual,
}

fn n(it: u32) -> usize {
    it as usize
}

impl<'a, 'g, 'v> T<'_, 'a, 'g, 'v> {
    // ---- names

    fn bare(&self, it: Thing) -> NamedItem {
        let instance = matches!(it, Thing::Instance(_) | Thing::Label(_, true));
        self.el
            .label_named(&self.label(it))
            .of_an_instance(instance)
    }

    /// Its text; of a projection's label, without the dot.
    fn label(&self, it: Thing) -> String {
        self.text(it).trim_start_matches('.').to_string()
    }

    fn boxed(&self, it: Thing) -> Box<NamedItem> {
        Box::new(self.bare(it))
    }

    fn all(&self, all: &[Thing]) -> Vec<NamedItem> {
        all.iter().map(|it| self.bare(*it)).collect()
    }

    fn perhaps(&self, it: Option<Thing>) -> Option<NamedItem> {
        it.map(|it| self.bare(it))
    }

    pub(super) fn kernel(&self, it: Thing) -> Option<KernelRef> {
        let Thing::Item(g) = it else { return None };
        Some(self.el.seen.row(GlobalId(g.0)).kernel)
    }

    /// As a term that is printed at the declaration would write it.
    fn as_printed(&self, it: Thing) -> NamedItem {
        match self.kernel(it).and_then(|it| self.el.whole_name_of(it)) {
            Some(whole) => self.el.named_in(&self.root.cx, whole),
            None => self.bare(it),
        }
    }

    fn constructor(&self, it: Thing) -> NamedItem {
        let whole = self.kernel(it).and_then(|it| self.el.whole_name_of(it));
        match self.kernel(it).zip(whole) {
            Some((KernelRef::Con(c), whole)) => self.el.constructor_named(None, (c, whole)),
            _ => self.bare(it),
        }
    }

    pub(super) fn sort_of(&self, c: GlobalId) -> String {
        let row = self.el.seen.row(c);
        match row.kind {
            GlobalKind::Con { sort } => self.el.seen.row(sort).name.to_string(),
            _ => row.name.to_string(),
        }
    }

    fn declared(&self) -> nr::Declared {
        let (tree, root) = (self.tree, self.tree.root());
        let all = match tree[root].kind {
            DeclKind::Mutual(all) => tree[all].to_vec(),
            _ => vec![root],
        };
        nr::Declared(all.into_iter().map(|d| self.bare(Thing::Decl(d))).collect())
    }

    fn of_the_module(&self, it: Thing) -> NamedItem {
        let (prefix, name) = (self.el.seen.prefix(), self.text(it));
        let module = prefix.strip_suffix('.').filter(|it| !it.is_empty());
        let whole = format!("{prefix}{}", self.declared_as(it));
        NamedItem::made(
            Some(&whole),
            module,
            names::written(&name).into_owned(),
            false,
        )
    }

    fn record(&self, it: Thing) -> Option<RecordId> {
        match self.kernel(it)? {
            KernelRef::Record(id) => Some(id),
            _ => None,
        }
    }

    fn private_fields(&self, record: Thing) -> Vec<NamedItem> {
        let Some(id) = self.record(record) else {
            return Vec::new();
        };
        let (el, fields) = (&*self.el, self.el.record_read(id).expect("admitted").fields);
        let hidden = (0..fields.len()).filter(|k| el.field_is_hidden(id, *k));
        el.fields_as_data(&Vec::from_iter(
            hidden.map(|k| el.terms().field(fields, k).0),
        ))
    }

    fn undetermined(&mut self, it: Meta) -> Undetermined {
        match it {
            Meta::Blank(b) => Undetermined::Meta(self.meta(b)),
            Meta::Level(k) => Undetermined::Level(self.level_meta(k)),
        }
    }

    // ---- text

    fn text_at(&mut self, at: Place) -> Option<TmRef> {
        let found = self.node(at);
        self.lacks |= found.is_none();
        found
    }

    fn quoted(&mut self, at: Place) -> Quoted {
        match self.node(at) {
            Some(node) => self.el.quoted(node),
            None => self.el.quoted_span(span(at)),
        }
    }

    /// The digits or the quoted text of the literal at this place.
    fn literal(&mut self, at: Place) -> String {
        match self.node(at).map(|it| self.el.ast.get(it)) {
            Some(A::Numeral(it) | A::Text(it)) => it.to_string(),
            Some(A::Dim(crate::ast::Dim::One)) => "1".into(),
            _ => "0".into(),
        }
    }

    /// The constructor's call at this place: its node, the candidates, the name as written.
    fn call(&mut self, at: Place) -> (Option<TmRef>, Vec<GlobalId>, String) {
        let Some(e) = self.text_at(at) else {
            return (None, Vec::new(), "?".into());
        };
        (Some(e), self.el.con_candidates(e), self.el.con_head(e).0)
    }

    /// Of the one candidate: its name, explicit fields and dimensions, and the explicit arguments written.
    fn counts(&mut self, at: Place) -> (NamedItem, usize, usize, usize) {
        let (e, candidates, name) = self.call(at);
        let (Some(e), Some(c)) = (e, candidates.first()) else {
            return (self.el.named_so(&name, None), 0, 0, 0);
        };
        let row = self.el.seen.row(*c);
        let dims = match row.kernel {
            KernelRef::Con(c) => (self.el.data_read(c.data)).map_or(0, |d| d.con(c).dims as usize),
            _ => 0,
        };
        let fields = row.telescope.iter().filter(|it| it.is_none()).count();
        let named = self.el.named_bare(row.name, None);
        (named, fields, dims, self.el.con_written_explicit(e))
    }

    // ---- terms

    fn both(&mut self, it: Shown) -> (Cx, Val) {
        (self.cx(it), self.val(it))
    }

    fn part(&mut self, it: Shown) -> Part {
        let (cx, v) = self.both(it);
        self.el.show_val(&cx, self.st, &v)
    }

    fn part_tm(&mut self, it: Shown) -> Part {
        let (cx, t) = (self.cx(it), self.tm(it));
        self.el.show_tm(&cx, self.st, t)
    }

    fn term_tm(&mut self, it: Shown) -> ShownTerm {
        ShownTerm::of(&self.part_tm(it))
    }

    fn whole(&mut self, it: Shown) -> ShownTerm {
        let (cx, v) = self.both(it);
        self.el.shown_whole(&cx, self.st, v)
    }

    /// `it` without its last argument, if that is explicit, the variable `k`, and named nowhere else.
    fn short_of(&self, cx: &Cx, it: TmId, k: u32) -> Option<TmId> {
        use antt_terms::syntax::{Ix, Tm};
        let ts = self.el.terms();
        let Tm::App(f, x) = ts.get(it) else {
            return None;
        };
        let (mut head, mut place, mut named) = (f, 0, false);
        while let Tm::App(g, _) = ts.get(head) {
            (head, place) = (g, place + 1);
        }
        let explicit = match ts.get(head) {
            Tm::Var(_) | Tm::OutS(_) => true,
            Tm::Def(d, _) => (self
                .el
                .seen
                .row_of_kernel(&[KernelRef::Def(d), KernelRef::Sealed(d)]))
            .is_some_and(|row| row.telescope.get(place).is_none_or(Option::is_none)),
            _ => false,
        };
        let depth = cx.lvl().0;
        crate::elab::derived::free_levels(ts, f, depth, &mut |l| named |= l == depth - 1 - k);
        (explicit && !named && ts.get(x) == Tm::Var(Ix(k))).then_some(f)
    }

    fn only_lines(&mut self, ty: impl Into<Option<Shown>>) -> Option<clauses::OnlyLines> {
        let t = self.tm(ty.into()?);
        crate::elab::shows::only_lines(self.el.terms(), t)
    }

    fn level_shown(&self, it: f::ShownLevel) -> crate::matter::ShownLevel {
        self.el.level_as_written(&self.level(it))
    }

    fn data_type(&mut self, it: Shown) -> Option<SortRef> {
        let v = self.both(it).1;
        match view(self.st, v) {
            View::Data { sort, .. } => Some(sort),
            _ => None,
        }
    }

    fn holds(&mut self, face: Shown) -> bool {
        let (cx, face) = (self.cx(face), self.tm(face));
        let phi = self.el.cof_val(&cx, self.st, face);
        cx.k.entails(self.st, phi)
    }

    /// `ty` without its subtypes and the proofs that it takes.
    fn opened(&mut self, cx: &Cx, mut ty: Val) -> Val {
        loop {
            ty = match view(self.st, ty) {
                View::SubTy(sub) => sub[0],
                View::Pi { dom, cod, .. } => match view(self.st, dom) {
                    View::PrfType(phi) if cx.k.entails(self.st, phi) => {
                        self.st.inst(cod, Val::STAR)
                    }
                    _ => return ty,
                },
                _ => return ty,
            }
        }
    }

    // ---- the shapes of refusals

    fn open<F: Into<M>>(
        &mut self,
        at: Span,
        b: Blank,
        finding: impl FnOnce(Box<clauses::Undetermined>) -> F,
    ) -> ElabError {
        let m = self.meta(b);
        self.el.finds_undetermined(m, at, finding)
    }

    fn rests(&self, at: Span, on: &str, finding: du::Finding) -> ElabError {
        self.el.finds_to_rest_on(at, on, || finding)
    }

    /// One type is shown; `stuck`: with what its head waits on.
    fn one<F: Into<M>>(
        &mut self,
        at: Span,
        ty: Shown,
        (stuck, side): (bool, As),
        finding: impl FnOnce(ShownTerm, Reason) -> F,
    ) -> ElabError {
        let (cx, v) = self.both(ty);
        let (shown, metas) = self.el.shown(&cx, self.st, &v, false);
        let mut why = self.el.whose(&metas);
        if stuck {
            let base = self.opened(&cx, v);
            why = why.then(self.el.waits_on(&cx, self.st, base));
        }
        let refusal = why.finds(at, |reason| finding(ShownTerm::of(&shown), reason));
        match side {
            As::Neither => refusal,
            As::Expected => refusal.with_sides(Some(shown), None),
            As::Actual => refusal.with_sides(None, Some(shown)),
        }
    }

    /// What the core has computed was too dear to compute again: the refusal is told plainly.
    fn gave_up(&mut self, at: Span) -> ElabError {
        self.lacks = true;
        ElabError::internal(at, "")
    }

    /// Of the text around the place.
    fn who_shares(&self, at: Place) -> ny::ReadAgain {
        use antt_tree::syntax::{DeclId, Tm as Text, TmId as Node};
        let (tree, holds) = (self.tree, |e| span(self.tree.at(e)).covers(span(at)));
        let names = |e| matches!(tree[Node::new(e)], Text::Pi(all, _) if tree[all].iter().any(|it| it.vars.len() > 1 && holds(it.ty)));
        let shared = |d| match tree[DeclId::new(d)].kind {
            DeclKind::Data { cons, .. } => tree[cons].iter().filter(|it| holds(it.ty)).count() > 1,
            _ => false,
        };
        match () {
            _ if (0..tree.tms()).any(names) => ny::ReadAgain::ForEachName,
            _ if (0..tree.decls()).any(shared) => ny::ReadAgain::ForEachConstructor,
            _ if at.end <= tree[tree.root()].name.at.start => ny::ReadAgain::ForEachDeclaration,
            _ => ny::ReadAgain::ForEachName,
        }
    }

    /// The place is that of a case of an `elim`.
    fn is_a_case(&self, at: Span) -> bool {
        let its = |it: &'_ A| matches!(it, A::Elim { cases, .. } if cases.iter().any(|c| c.con_span.start == at.start));
        self.el.ast.terms().any(its)
    }

    /// A record type is shown with its fields.
    fn by_fields<F: Into<M>>(
        &mut self,
        at: Span,
        ty: Shown,
        finding: impl FnOnce(ShownTerm, Vec<NamedItem>, Reason) -> F,
    ) -> (ElabError, Part) {
        let (cx, v) = self.both(ty);
        let base = self.opened(&cx, v);
        let head = self.st.head_in_a_share(base);
        let Some(tele) = self.st.record_tele(head) else {
            return (self.gave_up(at), self.el.show_val(&cx, self.st, &v));
        };
        let finding = |_: &Elab<'a>, of, fields, reason| finding(of, fields, reason);
        (self.el).refused_by_the_fields_of(&cx, self.st, (&v, &tele), at, finding)
    }

    /// Two types were found to differ. `shown`: which is read back first; `said`: whose blanks are explained first.
    fn differ<F: Into<M>>(
        &mut self,
        at: Span,
        [expected, actual]: [Shown; 2],
        why: Option<&Why>,
        (shown, said, sides): (Which, Which, bool),
        finding: impl Fn(ShownTerm, ShownTerm, Reason) -> F,
    ) -> ElabError {
        let ((cx, e), a) = (self.both(expected), self.val(actual));
        let why = why.map(|it| self.why_of(it, [expected, actual]));
        let [(want, of_want), (got, of_got)] = match shown {
            Which::Expected => self.el.show_two_vals_metas(&cx, self.st, &e, &a),
            Which::Actual => {
                let [got, want] = self.el.show_two_vals_metas(&cx, self.st, &a, &e);
                [want, got]
            }
        };
        let (mut metas, more) = match said {
            Which::Expected => (of_want, of_got),
            Which::Actual => (of_got, of_want),
        };
        metas.extend(more);
        let why = self.because(why.as_ref(), &metas);
        let refuse = |why: error::Legend| {
            let (e, a) = (ShownTerm::of(&want), ShownTerm::of(&got));
            let refusal = why.finds(at, |reason| finding(e, a, reason));
            match sides {
                true => refusal.with_sides(Some(want.clone()), Some(got.clone())),
                false => refusal,
            }
        };
        (self.el).noting_what_has_holes(&cx, self.st, &metas, (None, [a, e]), why, refuse)
    }

    fn because(&self, why: Option<&UnifyError>, metas: &ShownMetas) -> error::Why {
        match why {
            Some(why) => self.el.because_and_whose(why, metas),
            None => self.el.whose(metas).into(),
        }
    }

    /// By `two_types`. With no `why`, a binder does not fit its place. Whether a blank and a binder that no text names are shown.
    /// Records the two types, so that the session tells what they compute to.
    fn misfit<F: Into<M>>(
        &mut self,
        at: Span,
        [expected, actual]: [Shown; 2],
        why: Option<&Why>,
        finding: impl Fn(ShownTerm, ShownTerm, Reason) -> F,
    ) -> (ElabError, bool) {
        use crate::matter::{Compared, SideIs};
        let ((cx, e), a) = (self.both(expected), self.val(actual));
        let (want, got, metas) = self.el.two_types(&cx, self.st, &e, &a, at, false);
        let escapes = !metas.is_empty() && !metas.not_in_scope.is_empty();
        let (types, are) = (Compared::Types, [SideIs::Expected, SideIs::Found]);
        let texts = [want.print(), got.print()];
        let sides = [0, 1].map(|k| (are[k].words(), &*texts[k]));
        (self.el).compute_sides_later(
            &cx,
            self.st,
            at,
            types.words(),
            sides,
            &metas.printed,
            [e, a],
        );
        self.el.the_sides_are(types, are);
        let refuse = |why: error::Legend| {
            why.finds(at, |it| {
                finding(ShownTerm::of(&want), ShownTerm::of(&got), it)
            })
        };
        let Some(why) = why.map(|it| self.why(it, Some(expected))) else {
            return (refuse(self.el.whose(&metas)), escapes);
        };
        let why = self.el.because_and_whose(&why, &metas);
        let refuse = |why| refuse(why).with_sides(Some(want.clone()), Some(got.clone()));
        let compared = (None, [a, e]);
        let refusal = (self.el).noting_what_has_holes(&cx, self.st, &metas, compared, why, refuse);
        (refusal, escapes)
    }

    fn together(&mut self, [a, b]: [Shown; 2]) -> (Part, Part, error::Legend) {
        let ((cx, a), b) = (self.both(a), self.val(b));
        let [(a, mut metas), (b, more)] =
            (self.el).shown_together(&cx, self.st, None, [&a, &b], false, false);
        metas.extend(more);
        (a, b, self.el.whose(&metas))
    }

    /// A premise of `vin`, `vproj` or a pair at a composite type. `printed`: definitions with holes among the two are named.
    fn premise<F: Into<M>>(
        &mut self,
        at: Span,
        [ty, got, want]: [Shown; 3],
        (why, printed): (&Why, bool),
        finding: impl Fn(ShownTerm, ShownTerm, Reason) -> F,
    ) -> ElabError {
        let ((cx, g), w, ty) = (self.both(got), self.val(want), self.val(ty));
        let why = self.why(why, Some(got));
        let [(got, mut shown), (want, more)] =
            (self.el).shown_together(&cx, self.st, None, [&g, &w], false, false);
        shown.extend(more);
        let why = self.el.because(&why);
        let why = self.el.and_whose(why, &shown);
        let (shown, values) = match printed {
            true => (shown, [g, w]),
            false => (ShownMetas::default(), [w, g]),
        };
        let refuse = |why: error::Legend| {
            why.finds(at, |it| {
                finding(ShownTerm::of(&got), ShownTerm::of(&want), it)
            })
        };
        (self.el).noting_what_has_holes(&cx, self.st, &shown, (Some(ty), values), why, refuse)
    }

    /// The innermost entries of `cx`, but for proofs.
    pub(super) fn innermost(&mut self, cx: &Cx, how_many: u32) -> Vec<Val> {
        let all = (0..how_many.min(cx.k.lvl().0))
            .rev()
            .map(|i| cx.k.value(self.st, i));
        all.filter(|v| *v != Val::STAR).collect()
    }

    /// Their names, and whether each is a dimension.
    fn unwritten(&mut self, cx: &Cx, how_many: u32) -> Vec<(String, bool)> {
        let all = self.innermost(cx, how_many).into_iter();
        let name = |v| {
            (
                self.el.show_val(cx, self.st, &v).print().into_text(),
                v.tag() == antt_values::Tag::Dim,
            )
        };
        all.map(name).collect()
    }

    /// `cx` on the face, which is one clause.
    fn on_face(&mut self, cx: Cx, face: Shown) -> Cx {
        let (outer, face) = (self.cx(face), self.tm(face));
        let phi = self.el.cof_val(&outer, self.st, face);
        match self.el.branches(&cx, self.st, phi) {
            Branches::Split(mut one) if one.len() == 1 => cx.with_kernel(one.remove(0).1),
            _ => cx,
        }
    }

    /// Where a part meets the earlier one: its own equations, and these before the earlier one's.
    pub(super) fn meeting(&mut self, face: Shown, earlier: Shown) -> [Val; 2] {
        let (cx, phi, psi) = (self.cx(face), self.tm(face), self.tm(earlier));
        let [phi, psi] = [phi, psi].map(|it| self.el.cof_val(&cx, self.st, it));
        let mut clause = |phi: Val| match self.el.branches(&cx, self.st, phi) {
            Branches::Split(mut one) if one.len() == 1 => Some(one.remove(0)),
            _ => None,
        };
        let (Some((both, _)), Some((_, there))) = (clause(phi), clause(psi)) else {
            return [phi, phi];
        };
        let own = Vec::from_iter(both.0.into_iter().filter(|it| !there.entails(self.st, *it)));
        let both = (own.iter().rev()).fold(psi, |rest, it| self.st.both(*it, rest));
        let both = match self.el.branches(&cx, self.st, both) {
            Branches::Split(one) if one.len() == 1 => self.st.all_of(&one[0].0.0),
            _ => phi,
        };
        [
            if own.is_empty() {
                both
            } else {
                self.st.all_of(&own)
            },
            both,
        ]
    }

    fn formula(&mut self, cx: &Cx, it: Val) -> Face {
        let read = self.el.read_back_a_formula(cx, self.st, it);
        let (_, part, unnamed) = (self.el).show_formula_read_back(cx, cx, self.st, &read);
        (part, unnamed)
    }

    /// The binder of the tube whose body stands at `at`, if the text names it.
    pub(super) fn binder_of_a_tube(&mut self, at: Place) -> Option<crate::token::TokIx> {
        let body = self.node(at);
        let its = |node: &A| match node {
            A::Hcom { tubes, .. } | A::Com { tubes, .. } => {
                (tubes.iter().find(|it| Some(it.body) == body)).map(|it| it.dim)
            }
            _ => None,
        };
        (self.el.ast.terms().find_map(its)).filter(|j| self.el.text(*j) != "_")
    }

    /// Where the tube whose body stands at `at` starts: `j = r` by its binder, or `r`.
    fn start(&mut self, at: Place, r: Shown) -> ShownTerm {
        let ((cx, start), binder) = (self.both(r), self.binder_of_a_tube(at));
        let Some(j) = binder.filter(|_| start.tag() == antt_values::Tag::Dim) else {
            return ShownTerm::of(&self.el.show_val(&cx, self.st, &start));
        };
        let cx = cx.bind_id(
            self.st,
            self.el.name(j),
            self.el.binder_id(j),
            Val::INTERVAL,
        );
        let j = self.el.last_entry(&cx, self.st);
        let face = self.st.m.equation(j, start);
        let read = (self.el).read_back_a_formula(&cx, self.st, face);
        ShownTerm::of(&self.el.show_formula_read_back(&cx, &cx, self.st, &read).1)
    }

    fn face(&mut self, face: Shown, shown_in: Option<&Cx>) -> Face {
        let (cx, t) = (self.cx(face), self.tm(face));
        let phi = self.el.cof_val(&cx, self.st, t);
        let read = self.el.read_back_a_formula(&cx, self.st, phi);
        let shown_in = shown_in.unwrap_or(&cx);
        let (_, part, unnamed) = (self.el).show_formula_read_back(&cx, shown_in, self.st, &read);
        (part, unnamed)
    }

    /// Two parts of one former, or a tube and the cap, differ on `face`.
    fn parts(
        &mut self,
        at: Span,
        (face, earlier): (Shown, Option<Shown>),
        (ty, [got, want]): (Option<Shown>, [Shown; 2]),
        (why, are): (&Why, [SideIs; 2]),
        finding: impl Fn(ShownTerm, [ShownTerm; 2], UnnamedHypotheses, Reason) -> bm::Finding,
    ) -> ElabError {
        let ((cx, g), w, ty) = (self.both(got), self.val(want), ty.map(|it| self.val(it)));
        let cx = self.on_face(cx, face);
        let why = self.why(why, Some(got));
        let (face, of_the_face) = match earlier {
            Some(earlier) => {
                let (outer, [_, both]) = (self.cx(face), self.meeting(face, earlier));
                self.formula(&outer, both)
            }
            None => self.face(face, None),
        };
        let compared = match are.clone() {
            [SideIs::ThisPartOf { former }, SideIs::TheCap] => Some(On::PartAndTheCap { former }),
            [_, SideIs::EarlierPartOf { former }] => Some(On::PartAndAnEarlierPart { former }),
            _ => None,
        };
        let _printing = compared.map(|it| self.printing(at, &face, it));
        let [(got, mut shown), (want, more)] =
            (self.el).show_two_vals_metas_capped(&cx, self.st, ty, &g, &w);
        shown.extend(more);
        shown.after_what_no_text_names(of_the_face);
        shown.tells_of_its_hypotheses_apart();
        let why = self.el.because_and_whose(&why, &shown);
        let unnamed = self.sides_later(&cx, at, (&got, &want), are, &shown, [g, w]);
        let refuse = |why: error::Legend| {
            let sides = [ShownTerm::of(&got), ShownTerm::of(&want)];
            let found = |it| finding(ShownTerm::of(&face), sides, unnamed.clone(), it);
            Elab::with_unnamed_hyps(why.finds(at, found), &shown.unnamed_hyps)
        };
        (self.el).noting_what_has_holes(&cx, self.st, &shown, (ty, [g, w]), why, refuse)
    }

    /// A limit that is met while this lives leaves the refusal its kind, place and face.
    fn printing(&self, at: Span, face: &Part, compared: On) -> crate::elab::DecidingGuard {
        self.el.deciding(|| crate::elab::FailedFace {
            face: face.clone(),
            compared,
            at,
            steps: self.st.steps(),
        })
    }

    fn sides_later(
        &mut self,
        cx: &Cx,
        at: Span,
        (got, want): (&Part, &Part),
        are: [SideIs; 2],
        shown: &ShownMetas,
        values: [Val; 2],
    ) -> UnnamedHypotheses {
        let texts = (got.print(), want.print());
        let sides = [(are[0].words(), &*texts.0), (are[1].words(), &*texts.1)];
        let what = Compared::Values.words();
        (self.el).compute_sides_later(cx, self.st, at, what, sides, &shown.printed, values);
        self.el.the_sides_are(Compared::Values, are);
        let each = shown.unnamed_hyps.iter();
        UnnamedHypotheses(each.map(|h| self.el.named_bare(h, None)).collect())
    }

    /// The binders that stand between a cube's last dimension, the innermost entry of `cx`, and the body at `at`.
    fn further_binders(&mut self, cx: &Cx, at: Place, what: Meets) -> Vec<LamBinder> {
        let innermost = |it: &(u32, crate::ast::BinderId)| it.0 + 1 == cx.lvl().0;
        let last = cx.names_by_level().into_iter().find(innermost);
        let (Some(body), Some((_, last))) = (self.node(at), last) else {
            return Vec::new();
        };
        let el = &*self.el;
        let after = |all: Vec<LamBinder>| {
            let is_it = |b: &LamBinder| b.bound().is_some_and(|tok| el.binder_id(tok) == last);
            let k = all.iter().position(is_it)?;
            Some(all[k + 1..].to_vec())
        };
        let found = match what {
            Meets::LambdasBody => el.ast.terms().find_map(|node| match node {
                A::Lam(binders, under) => {
                    let (all, its) = el.ast.whole_lambda(binders, *under, false);
                    (its == body).then(|| after(all)).flatten()
                }
                _ => None,
            }),
            _ => self.back.decls.iter().find_map(|d| {
                use crate::ast::{ArgPat, Pat};
                let crate::scope::ScopedKind::Function { clauses, .. } = &d.kind else {
                    return None;
                };
                let its = |c: &&crate::scope::Clause| c.body == body && std::ptr::eq(&d.ast, el.ast);
                let crate::scope::ClauseLhs::Patterns { pats, .. } = &clauses.iter().find(its)?.lhs
                else {
                    return None;
                };
                let is_it = |q: &ArgPat| matches!(q, ArgPat::Explicit(Pat::Var(t) | Pat::Anon(t)) if el.binder_id(*t) == last);
                let k = pats.iter().position(is_it)?;
                let one = |q: &ArgPat| match q {
                    ArgPat::Explicit(Pat::Var(t)) => Some(LamBinder::Name(*t)),
                    ArgPat::Explicit(Pat::Anon(t)) => Some(LamBinder::Anon(*t)),
                    _ => None,
                };
                pats[k + 1..].iter().map(one).collect()
            }),
        };
        found.unwrap_or_default()
    }

    /// A term differs from what its type requires on a face. `cube`: what meets an extension type's boundary, and the binders that no text writes.
    fn off_its_boundary(
        &mut self,
        at: Place,
        cube: Option<(Meets, u32)>,
        [face, ty, got, want]: [Shown; 4],
        why: &Why,
    ) -> ElabError {
        let ((cx, g), w, ty) = (self.both(got), self.val(want), self.val(ty));
        let unwritten = cube.map_or(0, |it| it.1);
        let binders = self.unwritten(&cx, unwritten);
        let cx = self.on_face(cx, face);
        let (why, depth) = (self.why(why, Some(got)), cx.lvl().0);
        let escapes = match &why {
            UnifyError::Scope { meta, variable } if unwritten > 0 => {
                let site = self.el.metas.entry(*meta).origin.site();
                variable.1 >= depth - unwritten && at.start <= site.start && site.end <= at.end
            }
            _ => false,
        };
        let further = match cube {
            Some((what @ (Meets::LambdasBody | Meets::ClausesBody), _)) => {
                self.further_binders(&cx, at, what)
            }
            _ => Vec::new(),
        };
        let moved = (self.el).at_the_further_binders(&cx, self.st, &further, ty, [g, w]);
        let at = span(at);
        let (cx, ty, values) = moved.unwrap_or((cx, ty, [g, w]));
        let (face, of_the_face) = self.face(face, cube.map(|_| &cx));
        let compared = cube.map_or(On::TermAndTheFacesOfItsSubtype, |(what, _)| {
            let what = crate::elab::shows::what_meets_a_boundary(meets(what));
            On::WhatMeetsTheBoundaryOfItsExtensionType { what }
        });
        let _printing = self.printing(at, &face, compared);
        let [(got, mut shown), (want, more)] =
            (self.el).show_two_vals_metas_capped(&cx, self.st, Some(ty), &values[0], &values[1]);
        shown.extend(more);
        shown.after_what_no_text_names(of_the_face);
        let why = self.el.because(&why);
        let told = |it: &&crate::elab::shows::NotInScope| {
            let printed = names::shown(&it.name);
            !binders.iter().any(|(name, _)| *name == printed)
        };
        let left = Vec::from_iter(shown.not_in_scope.iter().filter(told).cloned());
        shown.not_in_scope = left.into();
        shown.tells_of_its_hypotheses_apart();
        let why = self.el.and_whose(why, &shown);
        let are = [SideIs::Found, SideIs::Required];
        let unnamed = self.sides_later(&cx, at, (&got, &want), are, &shown, values);
        let mut places = Vec::new();
        error::beneath_unwritten(&binders, &mut places);
        let one = |(name, dimension): &(String, bool)| clauses::UnwrittenBinder {
            name: self.el.named_so(name, None),
            dimension: *dimension,
        };
        let beneath = (!binders.is_empty())
            .then(|| Box::new(clauses::Beneath(binders.iter().map(one).collect())));
        let refuse = |why: error::Legend| {
            let [face, g, w] = [&face, &got, &want].map(ShownTerm::of);
            let (unnamed, waited) = (unnamed.clone(), None);
            let found = |reason| match cube {
                Some((what, _)) => bm::Finding::DiffersFromTheBoundaryOfItsExtensionType {
                    beneath: beneath.clone(),
                    face,
                    what: Box::new(crate::elab::shows::what_meets_a_boundary(meets(what))),
                    got: g,
                    want: w,
                    unnamed,
                    reason,
                    waited,
                },
                None => bm::Finding::DiffersFromTheFacesOfItsSubtype {
                    face,
                    got: g,
                    want: w,
                    unnamed,
                    reason,
                    waited,
                },
            };
            let sides = [(SideIs::Found, &got), (SideIs::Required, &want)];
            let mut refusal =
                (why.finds(at, found)).beginning_with_where_they_differ(Compared::Values, sides);
            refusal.related.extend(places.iter().cloned());
            if escapes {
                refusal.hint(" — a blank here cannot use a binder that the text leaves out: write a λ that binds it".to_string());
            }
            Elab::with_unnamed_hyps(refusal, &shown.unnamed_hyps)
        };
        (self.el).noting_what_has_holes(&cx, self.st, &shown, (Some(ty), values), why, refuse)
    }

    /// Of the λ that is refused at `binder`: how many names it has bound, and how many are left.
    fn names_of_a_lambda(&self, at: Place, binder: &p::AtBinder, bound: u32) -> (usize, usize) {
        use antt_tree::syntax::{LamBinder as B, Tm, TmId};
        let tree = self.tree;
        let names = |k: TmId| {
            let Tm::Lam(binders, _) = tree[k] else {
                return None;
            };
            let each = |it: &B| match *it {
                B::Var(x) | B::Implicit(_, x) => vec![Some(x)],
                B::Typed(xs, _) => tree[xs].iter().copied().map(Some).collect(),
                B::Pattern(..) => vec![None],
            };
            let all = Vec::from_iter(tree[binders].iter().flat_map(each));
            let nth = match *binder {
                p::AtBinder::Name { written } => {
                    (all.iter()).position(|x| x.map(Thing::Var) == Some(written))?
                }
                _ if tree.at(k) != at
                    || self
                        .in_hand
                        .is_some_and(|e| e != k && matches!(tree[e], Tm::Lam(..))) =>
                {
                    return None;
                }
                _ => all.iter().take(n(bound) + 1).rposition(Option::is_none)?,
            };
            Some((nth, all.len() - nth))
        };
        ((0..tree.tms()).map(TmId::new).find_map(names)).unwrap_or((n(bound), 1))
    }

    fn skeleton_of(&mut self, d: antt_tree::syntax::DeclId) -> Vec<Option<ImplicitBinder>> {
        let scoped = self.back.decls[d.ix()];
        let crate::scope::ScopedKind::Function { ty, .. } = &scoped.kind else {
            return Vec::new();
        };
        let around = self.el.in_arena(&scoped.ast);
        let skeleton = self.el.skeleton(*ty);
        self.el.back_to(around);
        skeleton
    }

    fn or_a_lambda(&mut self, at: Place, mut refusal: ElabError) -> ElabError {
        let c = self.call(at).2;
        refusal.hint(format!(" — `{c}` without all its arguments has only the type that its declaration gives it: for this type, write a λ that gives it its missing arguments and dimensions"));
        refusal
    }

    /// What a constructor's rule peels off `ty`.
    fn peeled(&mut self, ty: Shown) -> Peeled {
        let (outer, whole) = self.both(ty);
        let (mut cx, mut ty, mut terms, mut cubes) = (outer.clone(), whole, Vec::new(), Vec::new());
        loop {
            let (el, st) = (&*self.el, &mut *self.st);
            match view(st, ty) {
                View::Pi { name, dom, cod } => {
                    match view_unless_defined(st, dom) {
                        View::IType => cubes.push(false),
                        View::CofType | View::PrfType(_) => break,
                        _ if !cubes.is_empty() => break,
                        _ => terms.push(name),
                    }
                    cx = cx.bind_hidden(st, name, dom);
                    let x = el.last_entry(&cx, st);
                    ty = st.inst(cod, x);
                }
                View::Ext(node) => {
                    cubes.push(st.is_a_type_of_paths(node));
                    let mut is = Vec::new();
                    for name in st.ext_names(node) {
                        cx = cx.bind_hidden(st, name, Val::INTERVAL);
                        is.push(el.last_entry(&cx, st));
                    }
                    ty = st.dims(node, &is);
                }
                _ => break,
            }
        }
        Peeled {
            outer,
            whole,
            cx,
            reached: ty,
            terms,
            cubes,
        }
    }

    /// How the arguments of the call at `at` lie on the fields of the point constructor `c`.
    fn laid(&mut self, at: Place, c: Thing) -> Laid {
        let (mut it, mut args, mut next) = (Laid::default(), Vec::new(), self.text_at(at));
        while let Some(e) = next.take() {
            match self.el.ast.get(e) {
                A::App(f, arg) => {
                    args.insert(0, Some(arg.clone()));
                    next = Some(*f);
                }
                A::OpApp { args: operands, .. } => {
                    args.splice(0..0, operands.iter().map(|a| a.map(Arg::Explicit)));
                }
                _ => {}
            }
        }
        let Thing::Item(c) = c else { return it };
        let fields = self.el.seen.row(GlobalId(c.0)).telescope;
        (it.fields, it.args) = (fields.len(), args.len());
        let mut args = args.iter().peekable();
        for (k, field) in fields.iter().enumerate() {
            match (field, args.peek()) {
                (Some(x), Some(Some(Arg::Named(label, _)))) if self.el.fits(*label, x) => {
                    it.written += 1;
                }
                (Some(_), _) => {
                    it.left_out += 1;
                    continue;
                }
                (None, Some(None)) => it.open.push(k),
                (None, Some(_)) => it.written += 1,
                (None, None) => {
                    it.missing = Some(k);
                    break;
                }
            }
            args.next();
        }
        it
    }

    /// The hint that binders fill implicit fields too; `field`: the one that was refused.
    fn at_a_missing_field(
        &mut self,
        at: Place,
        c: Thing,
        field: usize,
        no: ElabError,
    ) -> ElabError {
        match (self.laid(at, c).missing, self.node(at), c) {
            (Some(first), Some(e), Thing::Item(c)) if first <= field => {
                (self.el).at_a_missing_field(no, (GlobalId(c.0), e), first..=field)
            }
            _ => no,
        }
    }

    fn bound(&self, names: &[Name]) -> tm::Bound {
        let one = |x: &Name| self.el.named_bare(&self.el.terms().name_str(*x), None);
        tm::Bound(names.iter().map(one).collect())
    }

    /// Of a name that two fields have: that it stands in the list of one of the record's `open` lines, if it does.
    fn perhaps_listed(&self, it: &f::TypeMismatch, mut refusal: ElabError) -> ElabError {
        use f::TypeMismatch as Y;
        let tree = self.tree;
        if let (
            Y::FieldNamedLikeAnOpenedOne { field, record }
            | Y::TwoOpenedFieldsNamedAlike { field, record, .. },
            DeclKind::Record { lines, .. },
        ) = (it, tree[tree.root()].kind)
        {
            let (name, ts) = (self.text(*field), self.el.terms());
            let listed = tree[lines].iter().filter_map(|it| it.opened);
            // (a name that is no field's own was given by a list further in)
            let fields = match self.kernel(*record) {
                Some(KernelRef::Record(r)) => self.el.record_read(r).map(|it| it.fields),
                _ => None,
            };
            let lent = fields.is_some_and(|all| {
                (0..all.len()).all(|k| *ts.name_str(ts.field(all, k).0) != *name)
            });
            if lent || (listed.flat_map(|it| &tree[it.1])).any(|it| tree.name(it.name.name) == name)
            {
                refusal.message.add_aside(&format!("(`{}` stands in the list of an `open` line, where `as` can give it another name)", names::shown(&name)));
            }
        }
        refusal
    }

    /// What the text at `at` is, which was read and is in no term.
    pub(super) fn dropped_text(&self, at: Place) -> String {
        use antt_tree::syntax::{CallId, LamBinder as B, Tm, TmId};
        let tree = self.tree;
        let within = |e: &TmId| tree.at(*e).start <= at.start && at.end <= tree.at(*e).end;
        let annotates = |k| match tree[TmId::new(k)] {
            Tm::Lam(binders, _) => tree[binders].iter().any(
                |it| matches!(*it, B::Typed(_, a) | B::Pattern(_, Some(a)) if tree.at(a) == at),
            ),
            _ => false,
        };
        if (0..tree.tms()).any(annotates) {
            return "this binder's annotation".into();
        }
        let calls = (0..tree.calls()).map(|k| tree[CallId::new(k)]);
        let around = calls.filter(|it| tree[it.args].iter().any(within));
        let Some(call) = around.max_by_key(|it| it.name_at.start) else {
            let calls_back = |k| match tree[TmId::new(k)] {
                Tm::App(head, _) if let Tm::Sibling(f) | Tm::Where(f) = tree[head] => {
                    matches!(tree[f].kind, DeclKind::Function { .. }) && within(&TmId::new(k))
                }
                _ => false,
            };
            return match (0..tree.tms()).any(calls_back) {
                true => "this recursive call".into(),
                false => "this parameter's type".into(),
            };
        };
        match &*self.text(Thing::Item(call.tactic)) {
            "grind" | "grind_qf" => "this entry of the list".into(),
            "rw⁻¹" => "this entry of the `rw` list".into(),
            tactic => format!("this entry of the `{tactic}` list"),
        }
    }

    /// The function in whose `where` block `it` stands.
    fn holds_the_block_of(&self, it: Thing) -> Option<Thing> {
        let (tree, Thing::Decl(g)) = (self.tree, it) else {
            return None;
        };
        let holds = |d: &antt_tree::syntax::DeclId| match tree[*d].kind {
            DeclKind::Function { clauses, .. } => {
                (tree[clauses].iter()).any(|c| tree[c.wheres].contains(&g))
            }
            _ => false,
        };
        let all = (0..tree.decls()).map(antt_tree::syntax::DeclId::new);
        { all }.find(holds).map(Thing::Decl)
    }

    /// What a telescope declares; a field behind its record.
    fn declares(&self, it: Thing) -> NamedItem {
        let root = self.tree.root();
        match (it, self.tree[root].kind) {
            (Thing::Text(_), DeclKind::Record { .. }) => {
                let name = format!("{}.{}", self.text(Thing::Decl(root)), self.text(it));
                self.el.named_bare(&name, None)
            }
            _ => self.bare(it),
        }
    }

    /// Whether the call in which the label at `at` stands has a block's parameter of that name already.
    fn the_block_gives(&self, at: Place, name: &str) -> bool {
        use antt_tree::syntax::{ArgKind, Tm, TmId};
        let tree = self.tree;
        let here = |a: &antt_tree::syntax::Arg| matches!(a.kind, ArgKind::Named(it, _) if it.label.at == at);
        let shared = (0..tree.tms()).find_map(|k| match tree[TmId::new(k)] {
            Tm::App(head, args) if tree[args].iter().any(here) => match tree[head] {
                Tm::Global(g, _) => self.el.module_prefix_of(&self.el.seen.row(GlobalId(g.0))),
                _ => None,
            },
            _ => None,
        });
        let params = tree[tree.blocks].iter().flat_map(|b| &tree[b.params]);
        let names = params
            .flat_map(|b| &tree[b.vars])
            .take(shared.map_or(0, |it| n(it.1)));
        names.into_iter().any(|x| tree.name(tree[*x].name) == name)
    }

    /// The implicit binder whose name stands at `at`.
    fn binder_at(&self, at: Place) -> Option<NamedItem> {
        let tree = self.tree;
        let mut all = (0..tree.vars()).map(|k| tree[antt_tree::syntax::Var::new(k)]);
        let x = all.find(|x| x.at == at)?;
        Some((self.el.named_bare(tree.name(x.name), None)).of_an_instance(x.instance))
    }

    /// The unifier's reason; of a pretype, with what to write instead.
    fn why_of(&mut self, why: &Why, [one, other]: [Shown; 2]) -> UnifyError {
        let mut why = self.why(why, Some(one));
        if let UnifyError::SolutionPretype { hint, .. } = &mut why {
            let hints = [self.tm(other), self.tm(one)]
                .map(|t| crate::elab::shows::line_hint(self.el.terms(), t));
            *hint = hints.into_iter().find(|it| !it.is_empty()).unwrap_or("");
        }
        why
    }

    /// What the elaborator knew of the text when it came to `at`.
    pub(super) fn arrive_at(&mut self, at: Place) {
        use antt_tree::syntax::DeclId;
        let tree = self.tree;
        let root = tree.root();
        let members = match tree[root].kind {
            DeclKind::Mutual(all) => tree[all].to_vec(),
            _ => vec![root],
        };
        // (the parameters of the blocks around stand before the first member)
        let inside = tree[tree.blocks].is_empty()
            || members
                .first()
                .is_some_and(|d| tree[*d].name.at.start <= at.start);
        let past = |d: &DeclId| match tree[*d].kind {
            DeclKind::Function { ty, .. } => {
                tree.at(ty).end <= at.start || at.end <= tree.at(ty).start && inside
            }
            _ => false,
        };
        let in_a_body = members.iter().all(past);
        self.el.signature_state = in_a_body.then_some(crate::report::Signature::Admitted);
    }
}

struct Peeled {
    outer: Cx,
    whole: Val,
    cx: Cx,
    reached: Val,
    terms: Vec<Name>,
    /// for each line or cube, whether it is a path
    cubes: Vec<bool>,
}

#[derive(Default)]
struct Laid {
    fields: usize,
    args: usize,
    written: usize,
    left_out: usize,
    /// the fields at a section's open places
    open: Vec<usize>,
    /// the first field that no argument reaches
    missing: Option<usize>,
}

impl Laid {
    fn counts(&self) -> Box<tm::Fields> {
        let (fields, implicit_left_out) = (self.fields, self.left_out);
        Box::new(tm::Fields {
            fields,
            implicit_left_out,
        })
    }
}

type Face = (
    Part,
    crate::elab::shows::Few<crate::elab::shows::NotInScope>,
);

fn boundary(t: &mut T<'_, '_, '_, '_>, at: Place, it: &f::BoundaryMismatch) -> ElabError {
    use bm::Finding as F;
    use f::BoundaryMismatch as B;
    let here = span(at);
    let are = |former: &clauses::Former, cap: bool| {
        let this = SideIs::ThisPartOf {
            former: former.clone(),
        };
        let earlier = SideIs::EarlierPartOf {
            former: former.clone(),
        };
        [this, if cap { SideIs::TheCap } else { earlier }]
    };
    match *it {
        B::CapOfAPairAtACompositeType {
            face,
            ty,
            want,
            got,
            ref reason,
        } => {
            let face = t.term_tm(face);
            t.premise(
                here,
                [ty, got, want],
                (reason, false),
                |got, want, reason| F::CapOfAPairAtACompositeType {
                    face: face.clone(),
                    want,
                    got,
                    reason,
                },
            )
        }
        B::SecondComponentOfAVin {
            face,
            ty,
            want,
            got,
            ref reason,
        } => {
            let face = t.term_tm(face);
            t.premise(
                here,
                [ty, got, want],
                (reason, false),
                |got, want, reason| F::SecondComponentOfAVin {
                    face: face.clone(),
                    want,
                    got,
                    reason,
                },
            )
        }
        B::SidesOfAPairAtACompositeTypeDisagree {
            face,
            earlier,
            ty,
            got,
            want,
            ref reason,
        } => {
            let (cx, [own, _]) = (t.cx(face), t.meeting(face, earlier));
            let (face, earlier) = (ShownTerm::of(&t.formula(&cx, own).0), t.term_tm(earlier));
            t.premise(
                here,
                [ty, got, want],
                (reason, true),
                |got, want, reason| {
                    let (face, earlier) = (face.clone(), earlier.clone());
                    F::SidesOfAPairAtACompositeTypeDisagree {
                        face,
                        earlier,
                        got,
                        want,
                        reason,
                    }
                },
            )
        }
        B::DiffersFromTheBoundaryOfItsExtensionType {
            unwritten,
            face,
            what,
            ty,
            got,
            want,
            ref reason,
            ..
        } => t.off_its_boundary(at, Some((what, unwritten)), [face, ty, got, want], reason),
        B::DiffersFromTheFacesOfItsSubtype {
            face,
            ty,
            got,
            want,
            ref reason,
            ..
        } => t.off_its_boundary(at, None, [face, ty, got, want], reason),
        B::PartsDisagree {
            former: of,
            face,
            earlier,
            ty,
            got,
            want,
            ref reason,
            ..
        } => {
            let (of, given) = (former(of), t.holds(face));
            let before = earlier;
            let earlier = (!t.holds(earlier)).then(|| ShownTerm::of(&t.face(earlier, None).0));
            let found = |face, [got, want]: [_; 2], unnamed, reason| F::PartsDisagree {
                former: of.clone(),
                face: (!given).then_some(face),
                earlier: earlier.clone(),
                got,
                want,
                unnamed,
                reason,
                waited: None,
            };
            t.parts(
                here,
                (face, Some(before)),
                (ty, [got, want]),
                (reason, are(&of, false)),
                found,
            )
        }
        B::TextDiffersBetweenAlternatives {
            face,
            earlier,
            ty,
            got,
            want,
            ref reason,
            ..
        } => {
            let before = earlier;
            let (given, earlier) = (t.holds(face), ShownTerm::of(&t.face(earlier, None).0));
            let found =
                |face, [got, want]: [_; 2], unnamed, reason| F::TextDiffersBetweenAlternatives {
                    face: (!given).then_some(face),
                    earlier: earlier.clone(),
                    got,
                    want,
                    unnamed,
                    reason,
                    waited: None,
                };
            let are = are(&clauses::Former::PartialElement, false);
            t.parts(
                here,
                (face, Some(before)),
                (Some(ty), [got, want]),
                (reason, are),
                found,
            )
        }
        B::TubeDoesNotStartAtTheCap {
            former: of,
            face,
            start,
            ty,
            got,
            want,
            ref reason,
            ..
        } => {
            let (of, start) = (former(of), t.start(at, start));
            let found = |face, [got, want]: [_; 2], unnamed, reason| F::TubeDoesNotStartAtTheCap {
                former: of.clone(),
                face,
                got,
                start: start.clone(),
                want,
                unnamed,
                reason,
                waited: None,
            };
            t.parts(
                here,
                (face, None),
                (Some(ty), [got, want]),
                (reason, are(&of, true)),
                found,
            )
        }
        B::BoundaryConditionFailedAfterWaiting { .. } => unreachable!("told elsewhere"),
    }
}

fn cannot_infer(t: &mut T<'_, '_, '_, '_>, at: Place, it: &f::CannotInfer) -> ElabError {
    use ci::Finding as F;
    use f::CannotInfer as C;
    let here = span(at);
    let finding = match *it {
        C::AgreementOfFacesWaits { waits_for } => {
            let m = waits_for.map(|b| t.meta(b));
            let waits_for = m.map(|m| Box::new(t.el.undetermined_as_data(m)));
            F::AgreementOfFacesWaits { waits_for }
        }
        C::BareHoleWhereNoTypeIsKnown => F::BareHoleWhereNoTypeIsKnown,
        C::BlankForABinderSort { wanted } => F::BlankForABinderSort {
            wanted: sort(wanted),
        },
        C::BlankForADimension => F::BlankForADimension,
        C::BlankWhereNoTypeIsKnown => F::BlankWhereNoTypeIsKnown,
        C::ConstructorAtAnOpenType {
            expected,
            undetermined,
        } => {
            let ((_, all, name), cx) = (t.call(at), t.cx(expected));
            let (constructor, each) = (
                t.el.named_so(&name, None),
                t.el.behind_their_types(&cx, &all),
            );
            let why = match all.len() > 1 {
                true => ci::StatesNoType::SeveralDeclareIt,
                false => ci::StatesNoType::NotExactlyApplied,
            };
            return t.open(here, undetermined, |undetermined| {
                F::ConstructorAtAnOpenType {
                    constructor,
                    why,
                    undetermined,
                    each,
                }
            });
        }
        C::SharedConstructorAtAnOpenType {
            call,
            expected,
            undetermined,
        } => {
            let ((_, all, name), cx) = (t.call(call), t.cx(expected));
            let (constructor, each) = (
                t.el.named_so(&name, None),
                t.el.behind_their_types(&cx, &all),
            );
            return t.open(here, undetermined, |undetermined| {
                F::SharedConstructorAtAnOpenType {
                    constructor,
                    undetermined,
                    each,
                }
            });
        }
        C::ConstructorNeedsItsType { call } => {
            let (_, all, name) = t.call(call);
            let each = t.el.behind_their_types(&t.root.cx, &all);
            F::ConstructorNeedsItsType {
                constructor: t.el.named_so(&name, None),
                each,
            }
        }
        C::DimensionWhereATermIsRead => F::DimensionWhereATermIsRead,
        C::EmptySystemAsAType => F::EmptySystemAsAType,
        C::ImplicitBinderAnswersNothing { written } => F::ImplicitBinderAnswersNothing {
            written: t.bare(written),
        },
        C::LevelLeftBlank => F::LevelLeftBlank,
        C::NamesNoImplicitOfTheSignature { written, ref here } => {
            F::NamesNoImplicitOfTheSignature {
                written: t.bare(written),
                here: t.all(here),
            }
        }
        C::NoTypeIsKnownHere { of } => F::NoTypeIsKnownHere {
            of: same!(of, CheckedOnly, ci::CheckedOnly: Unfold, Endpoint, Numeral, QuotedText, Lambda, EmptyRecord, Tuple, RecordValue, Elim, System, Hcom, Vin),
        },
        C::NotDeterminedByTheOpenedValue { open } => {
            let open = t.undetermined(open);
            F::NotDeterminedByTheOpenedValue {
                open: Box::new(t.el.first_open_as_data(open)),
            }
        }
        C::NotDeterminedByTheWhereBlock { function, open } => {
            let (open, root) = (t.undetermined(open), t.root());
            let all =
                t.el.tell_at_the_horizon(&root, t.st, Vec::new())
                    .unwrap_or_default();
            let its = all.iter().find(|it| it.span == here);
            let mut tried = its.map_or(Vec::new(), crate::report::tried_lines);
            tried.retain(|line| line.starts_with("tried:"));
            let line = |it: String| NotYet::of(Outstanding::WhatWasTriedForABlank, it.into());
            F::NotDeterminedByTheWhereBlock {
                function: t.bare(function),
                open: Box::new(t.el.first_open_as_data(open)),
                tried: tried.into_iter().map(line).collect(),
            }
        }
        C::NumeralAtAnOpenType {
            expected,
            undetermined,
        }
        | C::QuotedTextAtAnOpenType {
            expected,
            undetermined,
        } => {
            let ((cx, ty), m, text) = (t.both(expected), t.meta(undetermined), t.literal(at));
            let variable = t.el.variable_of_undetermined_type(&cx, t.st, m, ty);
            let variable = variable.map(|x| t.el.named_bare(&x, None));
            let text = t.el.quoted_as_kept(&text);
            return t.open(here, undetermined, |undetermined| match it {
                C::NumeralAtAnOpenType { .. } => F::NumeralAtAnOpenType {
                    digits: text,
                    variable,
                    undetermined,
                },
                _ => F::QuotedTextAtAnOpenType {
                    written: text,
                    variable,
                    undetermined,
                },
            });
        }
        C::ArgumentsOfAnImportAreNotThere => F::ArgumentsOfAnImportAreNotThere,
        C::OpenOfTwoRecords => F::OpenOfTwoRecords,
        C::PathConstructorShortOfItsDimensions => {
            let (constructor, explicit_fields, dimensions, written) = t.counts(at);
            F::PathConstructorShortOfItsDimensions {
                constructor,
                dimensions,
                explicit_fields,
                written,
            }
        }
        C::PatternOfARecordAtAnOpenType { undetermined } => {
            let found = |undetermined| F::PatternOfARecordAtAnOpenType { undetermined };
            return t.open(here, undetermined, found);
        }
        C::TuplePatternAtAnOpenType { undetermined } => {
            let found = |undetermined| F::TuplePatternAtAnOpenType { undetermined };
            return t.open(here, undetermined, found);
        }
        C::SectionOfAConstructorStatesNoType => {
            let (_, all, name) = t.call(at);
            F::SectionOfAConstructorStatesNoType {
                constructor: t.el.named_so(&name, None),
                why: match all.len() > 1 {
                    true => ci::SectionStatesNoType::SeveralDeclareIt,
                    false => ci::SectionStatesNoType::PathConstructor,
                },
            }
        }
        C::TacticAsATerm { tactic } => F::TacticAsATerm {
            tactic: t.bare(tactic),
        },
        C::TacticAtItsFullArityHasNoGoal
        | C::TacticCallEndedByAnOptionHasNoGoal
        | C::TacticThatCouldTakeFewerHasNoGoal
        | C::TacticThatCouldTakeMoreHasNoGoal
        | C::TacticWithNoArgumentHasNoGoal => {
            let node = t.text_at(at).map(|node| (node, t.el.ast.get(node)));
            let Some((
                _,
                A::Tactic {
                    tactic,
                    shape,
                    name_at,
                    args,
                    options,
                    ..
                },
            )) = node
            else {
                return ElabError::internal(here, "no call of a tactic stands here");
            };
            let (tactic, shape, name_at, at) = (*tactic, *shape, *name_at, here);
            let call = crate::elab::shows::call_words::Written {
                tactic,
                shape,
                name_at,
                args,
                options,
                at,
            };
            return t.el.tactic_needs_a_goal::<()>(call).expect_err("a refusal");
        }
        C::TcoeMayBeginElsewhere { actual, expected } => {
            let ((cx, has), starts) = (t.both(actual), t.val(expected));
            return t
                .el
                .tcoe_begins_elsewhere(&cx, t.st, None, [has, starts], here);
        }
        C::TermForTheKernelMentionsSomethingOpen {
            ref what,
            open,
            through,
        } => {
            use p::ForTheKernel as W;
            let an_entry = matches!(what, W::Entry);
            let what = match *what {
                W::TypeInABranch => {
                    "the type under this cofibration, in one of its branches,".into()
                }
                W::Entry => "this entry".into(),
                W::UniverseOfAType => "the universe of this type".into(),
                W::ParametersOfAnElim => "the data type this `elim` splits (its parameters)".into(),
                W::GoalOfAnElim => "the type this `elim` must produce".into(),
                W::ValueAroundACall => "a value around this call".into(),
                W::Clause if t.is_a_case(here) => "this case's body".into(),
                W::Clause => "this clause's body".into(),
                W::InstanceArgument {
                    binder,
                    head,
                    instance,
                } => {
                    let (x, head) = (t.binder(binder).shown(), t.text(head));
                    let head = names::shown(&head);
                    match instance.map(|it| t.text(it)) {
                        None => format!("the type of `{x}` of `{head}`"),
                        Some(c) => format!(
                            "the instance `{}`, which `{x}` of `{head}` may be,",
                            names::shown(&c)
                        ),
                    }
                }
            };
            let (open, through) = (t.undetermined(open), through.map(|b| t.meta(b)));
            t.el.metas.came_through.set(through);
            let mut refusal = t.el.not_fit_for_the_kernel(open, here, &what);
            if an_entry {
                t.el.asks_first_for((open, true), here, &mut refusal);
            }
            return refusal;
        }
        C::TypeDependsOnTheTermItself => F::TypeDependsOnTheTermItself,
        C::TypeOfAWhereFunctionMentionsSomethingOpen {
            function,
            outer,
            mentions,
        } => {
            let open = t.undetermined(mentions);
            F::TypeOfAWhereFunctionMentionsSomethingOpen {
                function: t.bare(function),
                outer: t.bare(t.holds_the_block_of(function).unwrap_or(outer)),
                mentions: Box::new(t.el.first_open_as_data(open)),
                decided_by: Box::new(t.el.what_decides(open)),
            }
        }
        C::UnfoldInMentionsSomethingOpen { mentions } => {
            let open = t.undetermined(mentions);
            let (mentions, decided_by) = (t.el.first_open_as_data(open), t.el.what_decides(open));
            F::UnfoldInMentionsSomethingOpen {
                mentions,
                decided_by,
            }
        }
        C::WhetherItIsAType { term, sort } => {
            let (term, m) = (t.term_tm(term), t.meta(sort));
            F::WhetherItIsAType {
                term,
                sort: Box::new(t.el.open_by_its_own_origin(m)),
            }
        }
    };
    ElabError::of(here, finding)
}

fn wrong_constructor(
    t: &mut T<'_, '_, '_, '_>,
    at: Place,
    it: &f::ConstructorOfWrongType,
) -> ElabError {
    use f::ConstructorOfWrongType as C;
    let (call, expected) = match *it {
        C::AtNoDataType { expected } => (at, expected),
        C::OfAnotherDataType { call, expected } => (call, expected),
    };
    let Peeled {
        outer,
        whole,
        cx,
        reached,
        ..
    } = t.peeled(expected);
    let (Some(mut head), all, _) = t.call(call) else {
        return ElabError::internal(span(at), "no constructor stands here");
    };
    while let A::App(f, _) = t.el.ast.get(head) {
        head = *f;
    }
    let whole = (cx.lvl() != outer.lvl()).then_some((&outer, &whole));
    let here = (head, span(at));
    match view(t.st, reached) {
        View::Data { sort, .. } => {
            (t.el).of_another_data_type((&outer, &cx), t.st, (&reached, sort), whole, &all, here)
        }
        _ if matches!(it, C::OfAnotherDataType { .. }) => t.gave_up(span(at)),
        _ => t.el.not_a_data_type(&cx, t.st, &reached, whole, &all, here),
    }
}

fn unadmitted(t: &mut T<'_, '_, '_, '_>, at: Place, it: &f::DependsOnUnadmitted) -> ElabError {
    use du::Finding as F;
    use f::DependsOnUnadmitted as D;
    let here = span(at);
    let (on, finding) = match *it {
        D::DataTypeOfAConstructorNotAdmitted { call } => {
            let (_, all, name) = t.call(call);
            let not = |c: &&GlobalId| !matches!(t.el.seen.row(**c).kernel, KernelRef::Con(_));
            let sort = all.iter().find(not).map_or(name.clone(), |c| t.sort_of(*c));
            let finding = F::DataTypeOfAConstructorNotAdmitted {
                constructor: t.el.named_so(&name, None),
                data_type: t.el.named_bare(&sort, None),
                one_of_several: all.len() != 1,
            };
            return t.rests(here, &sort, finding);
        }
        D::DerivedDefinitionsOfWhatWasNotAdmitted { sort } => (
            sort,
            F::DerivedDefinitionsOfWhatWasNotAdmitted { sort: t.bare(sort) },
        ),
        D::DerivedDefinitionsWereRefused { sort } => (
            sort,
            F::DerivedDefinitionsWereRefused {
                sort: t.bare(sort),
                why: underived(t, sort),
            },
        ),
        D::NotAdmitted { item } => (item, F::NotAdmitted { item: t.bare(item) }),
        D::OpenedRecordNotAdmitted { record } => (
            record,
            F::OpenedRecordNotAdmitted {
                record: t.bare(record),
            },
        ),
        D::UnfoldingOfIt { item } => (item, F::UnfoldingOfIt { item: t.bare(item) }),
        D::TypeOfAConstructorEndsInIt { item } => {
            return ElabError::of(here, F::TypeOfAConstructorEndsInIt { item: t.bare(item) });
        }
        D::WhereFunctionWasNotElaborated { function } => {
            let function = t.bare(function);
            return ElabError::of(here, F::WhereFunctionWasNotElaborated { function });
        }
    };
    t.rests(here, &t.text(on), finding)
}

fn underived(t: &T<'_, '_, '_, '_>, sort: Thing) -> NotYet {
    let why = match t.kernel(sort) {
        Some(KernelRef::Sort(s)) => t.el.underived(s).1,
        _ => String::new(),
    };
    NotYet::of(Outstanding::WhyNothingIsDerived, why.into())
}

fn no_data_type(t: &mut T<'_, '_, '_, '_>, at: Span, it: &f::ExpectedDataType) -> ElabError {
    use ed::Finding as F;
    use f::ExpectedDataType as E;
    match *it {
        E::ElimWithAMotiveOnAnOpenType { undetermined } => {
            t.open(at, undetermined, |undetermined| {
                F::ElimWithAMotiveOnAnOpenType { undetermined }
            })
        }
        E::ElimWithAMotiveOnNoDataType { actual } => {
            let (cx, ty) = t.both(actual);
            let shown = t.el.show_val(&cx, t.st, &ty);
            let actual = ShownTerm::of(&shown);
            let found = |reason| F::ElimWithAMotiveOnNoDataType { actual, reason };
            (t.el.waits_on(&cx, t.st, ty).finds(at, found)).with_sides_as_data(None, Some(shown))
        }
        E::FcoeAtADataTypeWithoutIndices { data_type } => {
            let data_type = t.as_printed(data_type);
            ElabError::of(at, F::FcoeAtADataTypeWithoutIndices { data_type })
        }
        E::TcoeAtADataTypeWithoutIndices { data_type } => {
            let data_type = t.as_printed(data_type);
            ElabError::of(at, F::TcoeAtADataTypeWithoutIndices { data_type })
        }
        E::LineOfATcoeIsAnother { data_type, line } => {
            let data_type = t.as_printed(data_type);
            t.one(at, line, (true, As::Neither), |line, reason| {
                F::LineOfATcoeIsAnother {
                    data_type,
                    line,
                    reason,
                }
            })
        }
        E::LineOfATcoeIsOpen {
            data_type,
            undetermined,
        } => {
            let data_type = t.as_printed(data_type);
            let found = |undetermined| F::LineOfATcoeIsOpen {
                data_type,
                undetermined,
            };
            t.open(at, undetermined, found)
        }
        E::LineOfAnFcoeIsNoDataType { line } => {
            t.one(at, line, (true, As::Neither), |line, reason| {
                F::LineOfAnFcoeIsNoDataType { line, reason }
            })
        }
        E::LineOfAnFcoeIsOpen { undetermined } => t.open(at, undetermined, |undetermined| {
            F::LineOfAnFcoeIsOpen { undetermined }
        }),
        E::TcoeOfAnOpenType { undetermined } => t.open(at, undetermined, |undetermined| {
            F::TcoeOfAnOpenType { undetermined }
        }),
        E::TcoeOfNoDataType { actual } => {
            t.one(at, actual, (true, As::Actual), |actual, reason| {
                F::TcoeOfNoDataType { actual, reason }
            })
        }
    }
}

fn no_function(t: &mut T<'_, '_, '_, '_>, at: Span, it: &f::ExpectedFunctionType) -> ElabError {
    use ef::Finding as F;
    use f::ExpectedFunctionType as E;
    let (expects, has) = ((false, As::Expected), (false, As::Actual));
    match *it {
        E::AppliedAtAnOpenType { undetermined } => t.open(at, undetermined, |undetermined| {
            F::AppliedAtAnOpenType { undetermined }
        }),
        E::LambdaAtAnOpenType { undetermined } => t.open(at, undetermined, |undetermined| {
            F::LambdaAtAnOpenType { undetermined }
        }),
        E::AppliedAtNoFunctionType { actual, head, left } => {
            let (cx, ty) = t.both(actual);
            let reached = view(t.st, ty);
            let over = crate::elab::shows::term::takes_no_argument(t.st, &reached)
                && !matches!(head, Thing::None | Thing::Var(_));
            let head = t.text(head);
            let over = (over && !head.contains([' ', ')'])).then_some(n(left));
            (t.el).applied_to_an_argument_too_many(&cx, t.st, &ty, at, over, &head)
        }
        E::ClauseBindsTooFewDimensions {
            writes,
            arity,
            expected,
            ..
        } => {
            let in_the_match = None;
            t.one(at, expected, expects, |expected, reason| {
                F::ClauseBindsTooFewDimensions {
                    writes: n(writes),
                    arity: n(arity),
                    expected,
                    reason,
                    in_the_match,
                }
            })
        }
        E::PatternAtNoFunctionType { pattern, expected } => {
            let (in_the_match, written, declared) = (None, None, None);
            let pattern = t.perhaps(pattern);
            t.one(at, expected, (true, As::Expected), |expected, reason| {
                F::PatternAtNoFunctionType {
                    pattern,
                    expected,
                    reason,
                    in_the_match,
                    written,
                    declared,
                }
            })
        }
        E::CubeAppliedToTooFewDimensions {
            given,
            arity,
            actual,
        } => {
            let (given, arity) = (n(given), n(arity));
            t.one(at, actual, has, |actual, reason| {
                F::CubeAppliedToTooFewDimensions {
                    given,
                    arity,
                    actual,
                    reason,
                }
            })
        }
        E::DeclaredImplicitAtNoFunctionType {
            head,
            implicit,
            actual,
        } => {
            let (head, implicit) = (t.boxed(head), t.boxed(implicit));
            t.one(at, actual, has, |actual, reason| {
                F::DeclaredImplicitAtNoFunctionType {
                    head,
                    implicit,
                    actual,
                    reason,
                }
            })
        }
        E::DimensionAppliedToAnArgument => ElabError::of(at, F::DimensionAppliedToAnArgument),
        E::LambdaAtNoFunctionType {
            at: ref binder,
            bound_already,
            expected,
        } => {
            let place = Place {
                start: at.start,
                end: at.end,
            };
            let (bound_already, left) = t.names_of_a_lambda(place, binder, bound_already);
            let binder = match *binder {
                p::AtBinder::Name { written } => ef::AtBinder::Name {
                    written: t.bare(written),
                },
                p::AtBinder::TuplePattern => ef::AtBinder::TuplePattern,
                p::AtBinder::PatternOfARecord => ef::AtBinder::PatternOfARecord,
            };
            let (cx, ty) = t.both(expected);
            let waits = !t.el.waits_on(&cx, t.st, ty).is_empty();
            t.one(at, expected, (true, As::Expected), |expected, reason| {
                F::LambdaAtNoFunctionType {
                    at: binder,
                    bound_already,
                    left,
                    expected,
                    waits,
                    reason,
                }
            })
        }
        E::LambdaBindsTooFewDimensions {
            binds,
            arity,
            expected,
        } => {
            let (binds, arity) = (n(binds), n(arity));
            t.one(at, expected, expects, |expected, reason| {
                F::LambdaBindsTooFewDimensions {
                    binds,
                    arity,
                    expected,
                    reason,
                }
            })
        }
        E::OpenPlaceOfASectionTakesNoArgument { of, at: ty } => {
            let (of, (_, v)) = (
                clauses::Operator(t.perhaps(of.filter(|it| !matches!(it, Thing::Var(_))))),
                t.both(ty),
            );
            let open = matches!(view(t.st, v), View::Flex(..));
            t.one(at, ty, (false, As::Neither), |at, reason| {
                F::OpenPlaceOfASectionTakesNoArgument {
                    of,
                    at,
                    open,
                    reason,
                }
            })
        }
        E::OperandsOfASectionShortOfACube {
            of,
            left,
            arity,
            actual,
        } => {
            let (of, left, arity) = (
                clauses::Operator(t.perhaps(of.filter(|it| !matches!(it, Thing::Var(_))))),
                n(left),
                n(arity),
            );
            t.one(at, actual, has, |actual, reason| {
                F::OperandsOfASectionShortOfACube {
                    of,
                    left,
                    arity,
                    actual,
                    reason,
                }
            })
        }
        E::SectionAtACubeOfMoreDimensions {
            open,
            arity,
            expected,
        } => {
            let (open, arity) = (n(open), n(arity));
            t.one(at, expected, expects, |expected, reason| {
                F::SectionAtACubeOfMoreDimensions {
                    open,
                    arity,
                    expected,
                    reason,
                }
            })
        }
        E::SectionLeavesMoreOpenThanIsBound {
            open,
            expected,
            binds,
        } => {
            let (open, binds) = (n(open), n(binds));
            t.one(at, expected, expects, |expected, reason| {
                F::SectionLeavesMoreOpenThanIsBound {
                    open,
                    expected,
                    binds,
                    reason,
                }
            })
        }
        E::SectionOfMorePlacesThanAreBound {
            open,
            bound,
            expected,
        } => {
            let (open, bound) = (n(open), n(bound));
            t.one(at, expected, expects, |expected, reason| {
                F::SectionOfMorePlacesThanAreBound {
                    open,
                    bound,
                    expected,
                    reason,
                }
            })
        }
    }
}

fn no_record(t: &mut T<'_, '_, '_, '_>, place: Place, it: &f::ExpectedRecord) -> ElabError {
    use er::Finding as F;
    use f::ExpectedRecord as E;
    let at = span(place);
    let (expects, has) = ((true, As::Expected), (true, As::Actual));
    let applied_first = |t: &mut T<'_, '_, '_, '_>, of: Shown, refusal| {
        let (cx, ty) = t.both(of);
        t.el.perhaps_applied_first(&cx, t.st, refusal, (ty, at))
    };
    match *it {
        E::OpenAtNoRecord { opens, actual } => {
            let opens = t.perhaps(opens);
            t.one(at, actual, has, |actual, reason| F::OpenAtNoRecord {
                opens,
                actual,
                reason,
            })
        }
        E::OpenedFieldOfNoDeclaredRecord { actual } => {
            let found = |actual, reason| F::OpenedFieldOfNoDeclaredRecord { actual, reason };
            t.one(at, actual, (true, As::Neither), found)
        }
        E::PatternOfARecordAtNoRecord { expected } => {
            let found = |expected, reason| F::PatternOfARecordAtNoRecord { expected, reason };
            t.one(at, expected, expects, found)
        }
        E::PositionAtAnOpenType {
            asked,
            undetermined,
        } => {
            let found = |undetermined| F::PositionAtAnOpenType {
                asked,
                undetermined,
            };
            t.open(at, undetermined, found)
        }
        E::ProjectionAtAnOpenType {
            field,
            undetermined,
        } => {
            let field = t.bare(field);
            let found = |undetermined| F::ProjectionAtAnOpenType {
                field,
                undetermined,
            };
            t.open(at, undetermined, found)
        }
        E::RecordValueAtAnOpenType { undetermined } => t.open(at, undetermined, |undetermined| {
            F::RecordValueAtAnOpenType { undetermined }
        }),
        E::TupleAtAnOpenType { undetermined } => t.open(at, undetermined, |undetermined| {
            F::TupleAtAnOpenType { undetermined }
        }),
        E::PositionAtNoProduct { asked, actual } => {
            let found = |actual, reason| F::PositionAtNoProduct {
                asked,
                actual,
                reason,
            };
            let refusal = t.one(at, actual, has, found);
            applied_first(t, actual, refusal)
        }
        E::ProjectionAtNoRecord { field, actual } => {
            let field = t.bare(field);
            let found = |actual, reason| F::ProjectionAtNoRecord {
                field,
                actual,
                reason,
            };
            let refusal = t.one(at, actual, has, found);
            applied_first(t, actual, refusal)
        }
        E::RecordValueAtNoRecordType { expected } => {
            let ty = t.both(expected).1;
            let at_a_universe = matches!(view(t.st, ty), View::Type);
            t.one(at, expected, expects, |expected, reason| {
                F::RecordValueAtNoRecordType {
                    expected,
                    at_a_universe,
                    reason,
                }
            })
        }
        E::TupleAtADeclaredRecord { expected } => {
            let found = |expected, reason| F::TupleAtADeclaredRecord { expected, reason };
            t.one(at, expected, (false, As::Expected), found)
        }
        E::TupleAtALabeledRecord { expected } | E::TuplePatternAtALabeledRecord { expected } => {
            let (refusal, shown) = t.by_fields(at, expected, |expected, fields, reason| match it {
                E::TupleAtALabeledRecord { .. } => F::TupleAtALabeledRecord {
                    expected,
                    fields,
                    reason,
                },
                _ => F::TuplePatternAtALabeledRecord {
                    expected,
                    fields,
                    reason,
                },
            });
            refusal.with_sides(Some(shown), None)
        }
        E::TupleAtNoProduct { expected } => {
            let ty = t.both(expected).1;
            let first = match t.node(place).map(|it| t.el.ast.get(it)) {
                Some(A::Tuple(parts)) => parts.first().copied(),
                _ => None,
            };
            let opens_a_lambda = |first: TmRef| {
                let before = Span::new(at.start as usize, t.el.span(first).start as usize);
                matches!(t.el.ast.get(first), A::Lam(..))
                    && t.el.written_at(before).trim_end() == "("
            };
            let a_lambda_was_meant = first.is_some_and(opens_a_lambda)
                && matches!(view(t.st, ty), View::Pi { .. } | View::Ext(_));
            t.one(at, expected, expects, |expected, reason| {
                F::TupleAtNoProduct {
                    expected,
                    reason,
                    a_lambda_was_meant,
                }
            })
        }
        E::TuplePatternAtNoProduct { expected } => {
            let found = |expected, reason| F::TuplePatternAtNoProduct { expected, reason };
            t.one(at, expected, (false, As::Expected), found)
        }
    }
}

fn no_type(t: &mut T<'_, '_, '_, '_>, at: Span, it: &f::ExpectedType) -> ElabError {
    use et::Finding as F;
    use f::ExpectedType as E;
    macro_rules! in_no_universe {
        ($name:ident { $($field:ident: $value:expr,)* } $is:ident, $ty:ident) => {
            F::$name { $($field: $value,)* $is: sortless($is), only_lines: t.only_lines($ty) }
        };
    }
    let finding = match *it {
        E::ArgumentOfAPrintedBlank { blank, argument_is } => F::ArgumentOfAPrintedBlank {
            blank: t.quoted(blank),
            argument_is: sort(argument_is),
        },
        E::ArgumentOfARecursiveFieldInNoUniverse {
            argument,
            argument_is,
            ty,
        } => in_no_universe!(
            ArgumentOfARecursiveFieldInNoUniverse { argument: t.perhaps(argument), } argument_is, ty
        ),
        E::BOfAVTypeInNoUniverse { b_is, ty } => in_no_universe!(BOfAVTypeInNoUniverse {} b_is, ty),
        E::BaseOfASubtype { base_is } => F::BaseOfASubtype {
            base_is: sort(base_is),
        },
        E::BinderSortAsATerm { written } => F::BinderSortAsATerm {
            written: sort(written),
        },
        E::CodomainOfAFunctionType { codomain_is } => F::CodomainOfAFunctionType {
            codomain_is: sort(codomain_is),
        },
        E::CofibrationAsATerm => F::CofibrationAsATerm,
        E::ComponentInNoUniverse {
            labeled,
            component_is,
            ty,
        } => {
            in_no_universe!(ComponentInNoUniverse { labeled: labeled, } component_is, ty)
        }
        E::FamilyOfAnExtensionTypeInNoUniverse { family_is, ty } => {
            in_no_universe!(FamilyOfAnExtensionTypeInNoUniverse {} family_is, ty)
        }
        E::FieldOfAConstructorInNoUniverse {
            field,
            field_is,
            ty,
        } => in_no_universe!(
            FieldOfAConstructorInNoUniverse { field: t.perhaps(field), } field_is, ty
        ),
        E::FieldOfARecordInNoUniverse {
            field,
            field_is,
            ty,
        } => {
            in_no_universe!(FieldOfARecordInNoUniverse { field: t.bare(field), } field_is, ty)
        }
        E::IndexInNoUniverse {
            index,
            index_is,
            ty,
        } => {
            in_no_universe!(IndexInNoUniverse { index: t.perhaps(index), } index_is, ty)
        }
        E::LetBindsABinderSort { binds, annotated } => F::LetBindsABinderSort {
            binds: sort(binds),
            annotated,
        },
        E::LineOfACoeInNoUniverse { line_is, ty } => {
            in_no_universe!(LineOfACoeInNoUniverse {} line_is, ty)
        }
        E::LineOfAComInNoUniverse { line_is, ty } => {
            in_no_universe!(LineOfAComInNoUniverse {} line_is, ty)
        }
        E::NotAType { term, actual } => {
            let ((cx, a), term) = (t.both(actual), t.tm(term));
            let term = if let antt_terms::syntax::Tm::The(_, it) = t.el.terms().get(term) {
                it
            } else {
                term
            };
            let (shown, of_type) = t.el.shown(&cx, t.st, &a, false);
            let (what, mut metas) = t.el.show_tm_metas(&cx, t.st, term);
            metas.extend(of_type);
            let stuck = t.el.waits_on(&cx, t.st, a);
            let (term, actual) = (ShownTerm::of(&what), ShownTerm::of(&shown));
            let found = |reason| F::NotAType {
                term,
                actual,
                reason,
            };
            let refusal = t.el.whose(&metas).then(stuck).finds(at, found);
            return refusal.with_sides(None, Some(shown));
        }
        E::ParameterInNoUniverse {
            parameter,
            parameter_is,
            ty,
        } => in_no_universe!(
            ParameterInNoUniverse { parameter: t.perhaps(parameter), } parameter_is, ty
        ),
        E::ParameterOfABlockInNoUniverse {
            parameter,
            parameter_is,
            ty,
        } => in_no_universe!(
            ParameterOfABlockInNoUniverse { parameter: t.perhaps(parameter), } parameter_is, ty
        ),
        E::SignatureIsABinderSort { signature_is } => F::SignatureIsABinderSort {
            signature_is: sort(signature_is),
        },
        E::TypeOfADataDeclarationEndsOtherwise => F::TypeOfADataDeclarationEndsOtherwise,
        E::TypeOfARecordDeclarationIsNoUniverse => F::TypeOfARecordDeclarationIsNoUniverse,
        E::TypeOfAnAxiomIsAPretype { axiom, as_written } => F::TypeOfAnAxiomIsAPretype {
            axiom: t.of_the_module(axiom),
            as_written,
        },
        E::UnfoldInOfNoType { sort: its } => F::UnfoldInOfNoType {
            sort: its.map(sort),
        },
    };
    ElabError::of(at, finding)
}

fn implicit_required(t: &mut T<'_, '_, '_, '_>, at: Span, it: &f::ImplicitRequired) -> ElabError {
    use f::ImplicitRequired as I;
    use ir::{Finding as F, NotFilled as N};
    use p::NotFilled as W;
    let (binder, head, wanted, why, forced_to) = match *it {
        I::ImplicitArgumentOfABinderSort { binder, head, is } => {
            let (binder, head, is) = (t.bare(binder), t.bare(head), sort(is));
