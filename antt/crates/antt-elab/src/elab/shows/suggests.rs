// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Hints for a type mismatch, chosen by the head of each type ([`Elab::what_the_two_types_suggest`]). They move no verdict.

use super::error::Legend;
use super::seen::Seen;
use super::termmap::{Uncounted, alike_where_read};
use super::unify::UnifyError;
use super::{Cx, Elab, View, meta, view};
use crate::elab::shows::kcx::*;
use crate::matter::reason::{Clause, Kinds};
use crate::span::Span;
use antt_terms::level::Level;
use antt_terms::syntax::{ConRef, RecordId, SortRef, Terms, Tm, TmId};

/// The kind of a type, read from its head after everything that may unfold here has unfolded.
#[derive(Clone, Copy, PartialEq)]
enum Former {
    Function,
    Path,
    /// any other extension type
    Cube,
    Universe,
    Data(SortRef),
    Record(RecordId),
    Tuple,
}

/// What [`Elab::what_the_two_types_suggest`] finds.
pub(super) struct Suggested {
    pub hint: Legend,
    /// the two are of different kinds, so no definition that does not unfold is in the way
    pub apart: bool,
    /// the hint names `omega`, so the laws of the operations that it reads are left out of the other hints
    pub of_numbers: bool,
    /// for each of the two types: it is written as a call of a definition of the path type, such as `a ≡ b`
    pub an_equation: [bool; 2],
}

fn spine(ts: &Terms, mut t: TmId) -> (Tm, Vec<TmId>) {
    let mut args = Vec::new();
    loop {
        match ts.get(t) {
            Tm::App(f, a) => (t, _) = (f, args.push(a)),
            Tm::OutS(inner) => t = inner,
            head => break (head, args.into_iter().rev().collect()),
        }
    }
}

/// The type and the two ends of `t`, if it is a call of a definition that is the type of paths (`true`), or that type written out.
fn ends(seen: Seen<'_>, t: TmId) -> Option<(bool, [TmId; 3])> {
    let ts = seen.terms();
    match spine(ts, t) {
        (Tm::Def(d, _), args) => {
            let (body, &[ty, a, b]) = (seen.def_body_read(d)?.term()?, &args[..]) else {
                return None;
            };
            antt_text::copy::is_the_type_of_paths(ts, body).then_some((true, [ty, a, b]))
        }
        _ => (ts.ext_parts(t)).and_then(|(_, ty, faces)| {
            (ts.as_path_boundary(faces)).map(|(a, b)| (false, [ty, a, b]))
        }),
    }
}

fn is_called(seen: Seen<'_>, sort: SortRef, name: &str) -> bool {
    (seen.data_read(sort.data)).is_some_and(|it| *it.sorts[sort.sort as usize].name == *name)
}

/// Whether `t` is, under native `suc`s, a call of an operation that `omega` reads, or reads at a numeral's divisor.
fn is_arithmetic(seen: Seen<'_>, mut t: TmId) -> bool {
    let ts = seen.terms();
    while let Tm::Con(ConRef { data, .. }, fields) = ts.get(t)
        && let [field] = ts.arg_vec(fields)[..]
        && is_called(seen, SortRef { data, sort: 0 }, "Prim.Native.Nat.ℕ")
    {
        t = field;
    }
    matches!(spine(ts, t).0, Tm::Def(d, _) if seen.def_read(d).is_some_and(|it| {
        crate::report::omega_reads(it.name) || ["Prim.Native.Nat.◌/◌", "Prim.Native.Nat.◌%◌"].contains(&&**it.name)
    }))
}

impl Elab<'_> {
    /// The hint for a term at `at` that has the second of `types` where the first is expected. `printed`: the two as they are quoted, if both are.
    pub(super) fn what_the_two_types_suggest(
        &self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        types: [Val; 2],
        printed: Option<[TmId; 2]>,
        at: Span,
    ) -> Suggested {
        use Former::*;
        let [wants, has] = types.map(|ty| match view(st, ty) {
            View::Pi { dom, .. } => (!st.is_a_binder_sort(dom)).then_some(Function),
            View::Ext(node) if st.is_a_type_of_paths(node) => Some(Path),
            View::Ext(_) => Some(Cube),
            View::Type => Some(Universe),
            View::Data { sort, .. } => Some(Data(sort)),
            View::Record { id, .. } => Some(Record(id)),
            View::RecTy(_) | View::Labeled(_) => Some(Tuple),
            _ => None,
        });
        let ts = self.terms();
        let (ends, of_numbers) = self.seen.for_a_refusal_alone(|seen| {
            let ends = printed.map_or([None; 2], |both| both.map(|t| ends(seen, t)));
            let is = |former, name| matches!(former, Some(Data(s)) if is_called(seen, s, name));
            let order = |former| is(former, "Prim.Native.Nat.◌≤◌");
            let a_sum = |t: &TmId| is_arithmetic(seen, *t);
            let sums = |k: usize| ends[k].is_some_and(|(_, all)| all.iter().any(a_sum));
            let one_type =
                matches!(ends, [Some((_, [a, ..])), Some((_, [b, ..]))] if self.of_one_head(a, b));
            let of_numbers = printed.filter(|[goal, _]| {
                let mut open = false;
                super::derived::free_levels(ts, *goal, cx.k.lvl().0, &mut |_| open = true);
                self.metas.undetermined_in(ts, *goal, true).is_none()
                    && !matches!(has, Some(Function | Universe))
                    && (order(wants)
                        || is(wants, "Prim.⊥") && (order(has) || sums(1))
                        // (a closed equation that is refused is false, or waits for a definition)
                        || open && wants == Some(Path) && (sums(0) || sums(1) && one_type))
            });
            let of_numbers = of_numbers.map(|_| Kinds::AFactAboutNumbers {
                an_equation_for_none: has == Some(Path) && has != wants,
            });
            (ends, of_numbers)
        });
        let extension = |it| matches!(it, Path | Cube);
        let apart = (wants.zip(has))
            .filter(|&(wants, has)| wants != has && !(extension(wants) && extension(has)));
