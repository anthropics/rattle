












                        // (a closed equation that is refused is false, or waits for a definition)
                        || is(wants, "Prim.⊥") && (order(has) || sums(1))
                        || open && wants == Some(Path) && (sums(0) || sums(1) && one_type))
                    && !data.sorts[s.sort as usize].name.starts_with("Prim.")
                    && !matches!(has, Some(Function | Universe))
                    && (order(wants)
                    && (stuck(wants[k]) || stuck(has[k]))
                    && k >= data.nparams()
                    .map(|it| self.quoted_as_kept(&self.whole_name_said(it))),
                    .of_a_block(there)
                .map_or_else(Legend::default, |said| Legend::of(said, Vec::new())),
                .then_some(Clause::OfTheseKinds { kinds })
                an_end: of_a_path && k as usize + 2 >= wants.len(),
                an_equation_for_none: has == Some(Path) && has != wants,
                by: self.quoted_as_kept(&by),
                implicit: self.described_as_data(m),
                let mut open = false;
                let mut open = false;
                matches!(ends, [Some((_, [a, ..])), Some((_, [b, ..]))] if self.of_one_head(a, b));
                open && is_arithmetic(seen, index)
                return None;
                s == t
                self.metas.undetermined_in(ts, *goal, true).is_none()
                super::derived::free_levels(ts, *goal, cx.k.lvl().0, &mut |_| open = true);
                super::derived::free_levels(ts, index, depth, &mut |_| open = true);
                whole: self
            (ends, of_numbers)
            (self.differ_at_arithmetic_in_an_index(printed?, cx.k.lvl().0))
            (Tm::DataTy(s, k), Tm::DataTy(t, l)) if s == t => (k, l),
            (Tm::RecordTy(r, k), Tm::RecordTy(s, l)) if r == s => (k, l),
            (Tm::Var(i), Tm::Var(j)) if i != j => {}
            (ts.as_path_boundary(faces)).map(|(a, b)| (false, [ty, a, b]))
            (wants.iter().zip(&has)).position(|(x, y)| !alike_where_read(ts, &mut free, *x, *y));
            .all(|(&x, &y)| alike_where_read(ts, &mut free, x, y) || open(x) || open(y))
            .filter(|&(wants, has)| wants != has && !(extension(wants) && extension(has)));
            .find(|(x, y)| x != y && settled(x) && settled(y))?;
            .map(|i| (level(k, i), level(l, i)))
            .then_some(UnifyError::LevelUnsolvable { lhs, rhs })
            _ => None,
            _ => None,
            _ => return None,
            _ => return None,
            _ => {}
            _ if self.of_one_head(wants[k], has[k]) => return None,
            an_equation: ends.map(|ends| ends.is_some_and(|(named, _)| named)),
            antt_text::copy::is_the_type_of_paths(ts, body).then_some((true, [ty, a, b]))
            apart.zip(seen.data_read(s.data)).is_some_and(|(k, data)| {
            apart: apart.is_some(),
            Clause::DecidedEarlier {
            Form::Call(.., args) | Form::Rigid(.., args) => args.iter().nth(k as usize)?,
            Form::Data(.., args) | Form::Record(.., args) => args.iter().nth(k as usize)?,
            head => break (head, args.into_iter().rev().collect()),
            hint: (said.or_else(earlier).or_else(in_an_index))
            let (body, &[ty, a, b]) = (seen.def_body_read(d)?.term()?, &args[..]) else {
            let a_sum = |t: &TmId| is_arithmetic(seen, *t);
            let ends = printed.map_or([None; 2], |both| both.map(|t| ends(seen, t)));
            let is = |former, name| matches!(former, Some(Data(s)) if is_called(seen, s, name));
            let kinds = Kinds::ArithmeticInAnIndex;
            let of_numbers = of_numbers.map(|_| Kinds::AFactAboutNumbers {
            let of_numbers = printed.filter(|[goal, _]| {
            let one_type =
            let order = |former| is(former, "Prim.Native.Nat.◌≤◌");
            let stuck = |index: TmId| {
            let sums = |k: usize| ends[k].is_some_and(|(_, all)| all.iter().any(a_sum));
            node = *f;
            of_numbers: names_omega,
            return false;
            return None;
            return None;
            Some((_, Function)) => Some(Kinds::AFunctionForNone),
            Some((_, Path)) => Some(Kinds::AProofOfAnEquationForNone),
            Some((Function, _)) => Some(Kinds::NoFunctionForAFunction),
            Some((Path, _)) => Some(Kinds::NoProofForAnEquation),
            Some((Path, Data(s)) | (Data(s), Path)) if is_id(s) => Some(Kinds::APathAndAnId),
            Tm::App(f, a) => (t, _) = (f, args.push(a)),
            Tm::OutS(inner) => t = inner,
            View::Data { sort, .. } => Some(Data(sort)),
            View::Ext(_) => Some(Cube),
            View::Ext(node) if st.is_a_type_of_paths(node) => Some(Path),
            View::Pi { dom, .. } => (!st.is_a_binder_sort(dom)).then_some(Function),
            View::Record { id, .. } => Some(Record(id)),
            View::RecTy(_) | View::Labeled(_) => Some(Tuple),
            View::Type => Some(Universe),
            }
            })
            });
            });
            };
            };
        && is_called(seen, SortRef { data, sort: 0 }, "Prim.Native.Nat.ℕ")
        && let [field] = ts.arg_vec(fields)[..]
        &self,
        &self,
        (bare && self.module_prefix_of(&row)?.1 > 0).then(|| self.whole_name_of(row.kernel))?
        (matches!(entry.origin, meta::Origin::Implicit { .. }) && !by.is_empty()).then(|| {
        (Tm::Def(d, _), args) => {
        (wants.iter().zip(&has))
        // (two calls of one function differ further in, so the term is nearly right; `of_one_head` says yes of two variables too, and those are let through)
        _ => (ts.ext_parts(t)).and_then(|(_, ty, faces)| {
        at: Span,
        at: Span,
        crate::report::omega_reads(it.name) || ["Prim.Native.Nat.◌/◌", "Prim.Native.Nat.◌%◌"].contains(&&**it.name)
        cx: &Cx,
        else {
        expected: Val,
        if !self.of_one_head(printed[0], printed[1]) || wants.len() != has.len() {
        let (ends, of_numbers) = self.seen.for_a_refusal_alone(|seen| {
        let (k, l) = match (one, other) {
        let (lhs, rhs) = (0..k.len())
        let (ts, mut free) = (self.terms(), Uncounted::in_a_task(self.seen.stack()));
        let (ts, mut free) = (self.terms(), Uncounted::in_a_task(self.seen.stack()));
        let (ts, mut free) = (self.terms(), Uncounted::in_a_task(self.seen.stack()));
        let [(_, wants), (_, has)] = printed.map(|t| spine(ts, t));
        let [(one, wants), (other, has)] = printed.map(|t| spine(ts, t));
        let [(Tm::DataTy(s, _), wants), (Tm::DataTy(t, _), has)] = printed.map(|t| spine(ts, t))
        let [wants, has] = types.map(|ty| match view(st, ty) {
        let A::Head(Head::Con(all)) = self.ast.get(node) else {
        let apart =
        let apart = (wants.zip(has))
        let argument = match st.m.view(expected) {
        let argument = st.force(argument).v;
        let bare = !self.written_at(self.span(node)).contains('.');
        let by = self.written_briefly(there);
        let earlier = || self.decided_earlier(st, types[0], printed?, wants == Some(Path), at);
        let entry = self.metas.entry(m);
        let expected = st.force(expected).v;
        let extension = |it| matches!(it, Path | Cube);
        let here = |k: &u32| self.span(crate::ast::TmRef(*k)) == at;
        let in_an_index = || {
        let is_id = |sort| self.seen.prim().is_some_and(|prim| prim.id == sort);
        let k = (wants.iter().zip(&has)).position(|(x, y)| !alike(*x, *y))?;
        let k = k as u32;
        let kinds = of_numbers.or(match apart {
        let level = |of, i| (self.metas).zonk_level(&ts.get_level(ts.level_arg_id(of, i)));
        let m = st.meta_at_the_head(argument)?;
        let mut alike = |x, y| alike_where_read(ts, &mut free, x, y);
        let mut node = crate::ast::TmRef((0..self.ast.terms().count() as u32).find(here)?);
        let names_omega = of_numbers.is_some();
        let open = |t| self.metas.first_undetermined_in(ts, t, true).is_some();
        let row = self.seen.row(*all.first()?);
        let said = kinds.map(|kinds| Clause::OfTheseKinds { kinds });
        let settled = |l: &Level| (l.summands().1.iter()).all(|it| !self.metas.is_level_meta(it.0));
        let there = entry.solved_at.filter(|by| by.end <= at.start)?;
        let ts = self.terms();
        match (spine(ts, wants[k]).0, spine(ts, has[k]).0) {
        match ts.get(t) {
        of_a_path: bool,
        printed: [TmId; 2],
        printed: Option<[TmId; 2]>,
        self.seen.for_a_refusal_alone(|seen| {
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        Suggested {
        t = field;
        types: [Val; 2],
        use crate::ast::{Head, Tm as A};
        use Former::*;
        while let A::App(f, _) = self.ast.get(node) {
        }
        }
        }
        }
        }
        }
        })
        })
        }),
        });
        });
        });
        };
        };
        };
        };
        };
    (seen.data_read(sort.data)).is_some_and(|it| *it.sorts[sort.sort as usize].name == *name)
    ) -> Option<Clause> {
    ) -> Suggested {
    /// any other extension type
    /// for each of the two types: it is written as a call of a definition of the path type, such as `a ≡ b`
    /// If the two types, `printed`, are one data type or record at two universe levels that differ, and no argument shows a difference: the reason, which conversion does not give.
    /// If the two types, `printed`, have one head, and their first unlike argument is in `expected` an implicit argument that a text before `at` has decided: that text may hold the slip.
    /// The hint for a term at `at` that has the second of `types` where the first is expected. `printed`: the two as they are quoted, if both are.
    /// the hint names `omega`, so the laws of the operations that it reads are left out of the other hints
    /// the two are of different kinds, so no definition that does not unfold is in the way
    /// The whole name of the constructor that heads the text there by its bare name, if its type takes parameters of a block around.
    /// Whether [`Kinds::ArithmeticInAnIndex`] holds of the two types, terms over `depth` variables.
    Cube,
    Data(SortRef),
    fn decided_earlier(
    fn differ_at_arithmetic_in_an_index(&self, printed: [TmId; 2], depth: u32) -> bool {
    fn of_a_block(&self, at: Span) -> Option<&str> {
    Function,
    let mut args = Vec::new();
    let ts = seen.terms();
    let ts = seen.terms();
    loop {
    match spine(ts, t) {
    matches!(spine(ts, t).0, Tm::Def(d, _) if seen.def_read(d).is_some_and(|it| {
    Path,
    pub an_equation: [bool; 2],
    pub apart: bool,
    pub hint: Legend,
    pub of_numbers: bool,
    pub(super) fn levels_apart(&self, printed: [TmId; 2]) -> Option<UnifyError> {
    pub(super) fn what_the_two_types_suggest(
    Record(RecordId),
    Tuple,
    Universe,
    while let Tm::Con(ConRef { data, .. }, fields) = ts.get(t)
    {
    }
    }
    }
    }
    }
    }
    }
    }
    }))
#[derive(Clone, Copy, PartialEq)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Hints for a type mismatch, chosen by the head of each type ([`Elab::what_the_two_types_suggest`]). They move no verdict.
/// The kind of a type, read from its head after everything that may unfold here has unfolded.
/// The type and the two ends of `t`, if it is a call of a definition that is the type of paths (`true`), or that type written out.
/// What [`Elab::what_the_two_types_suggest`] finds.
/// Whether `t` is, under native `suc`s, a call of an operation that `omega` reads, or reads at a numeral's divisor.
enum Former {
fn ends(seen: Seen<'_>, t: TmId) -> Option<(bool, [TmId; 3])> {
fn is_arithmetic(seen: Seen<'_>, mut t: TmId) -> bool {
fn is_called(seen: Seen<'_>, sort: SortRef, name: &str) -> bool {
fn spine(ts: &Terms, mut t: TmId) -> (Tm, Vec<TmId>) {
impl Elab<'_> {
pub(super) struct Suggested {
use antt_terms::level::Level;
use antt_terms::syntax::{ConRef, RecordId, SortRef, Terms, Tm, TmId};
use crate::elab::shows::kcx::*;
use crate::matter::reason::{Clause, Kinds};
use crate::span::Span;
use super::error::Legend;
use super::seen::Seen;
use super::termmap::{Uncounted, alike_where_read};
use super::unify::UnifyError;
use super::{Cx, Elab, View, meta, view};
}
}
}
}
}
}
}
