// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Where length decides: a wordy call yields to a brief unfolding, and a lengthy value to the call behind it.

use super::super::calls::{Asked, Head, Link, WrittenCalls, arguments};
use super::super::read::{At, Frame, How, Q, Reader, Unfolding, Whnf};
use super::fires::{Sort, waiting};
use super::texts::{NODES_LOOKED_AT, projected_parameters};
use antt_terms::quote::LEFT_OUT;
use antt_terms::syntax::{Fields, Ix, Terms, Tm, TmId};
use antt_text::readback::Stands;
use antt_values::{Tag, Val, View};

/// A call of this many words or more is long.
const LONG: usize = 5;
/// From so many cells on, the reader gets the call in place of the cells.
const LONG_LIST: usize = 64;
/// How many values a reading for length reads. The rest is left out.
const MEASURED: u32 = 256;
/// The same with the arguments that a text leaves out, which may be far larger.
const CHECKED: u32 = 1 << 14;

/// How many labels are printed for these fields: none for a tuple.
fn labels(ts: &Terms, fields: Fields) -> usize {
    let by_place = |k: usize| *ts.name_str(ts.field(fields, k).0) == *k.to_string();
    match fields.len() > 1 && (0..fields.len()).all(by_place) {
        true => 0,
        false => fields.len(),
    }
}

/// A rough word count of `t` (under `depth` binders) as printed, and whether an author could paste it here. Numerals and labels count one, projections and
/// omitted arguments nothing, though the latter must paste too. An unread part, a raw eliminator or a name out of reach spoils the paste. The branches of an
/// eliminator are counted only with `cases`.
pub(in super::super) fn words(
    (t, depth): (TmId, u32),
    calls: &WrittenCalls<'_>,
    cases: bool,
) -> (usize, bool) {
    let (ts, seen) = (calls.seen.terms(), calls.seen);
    let (mut count, mut pastes, mut todo) = (0, true, vec![(t, depth, true)]);
    while let Some((t, depth, shown)) = todo.pop() {
        let form = ts.get(t);
        let (left_out, parts) = match form {
            Tm::App(..) => {
                let (mut head, mut all) = (t, Vec::new());
                while let Tm::App(f, x) = ts.get(head) {
                    all.push((x, 0));
                    head = f;
                }
                all.reverse();
                if let (Tm::Elim(..), false) = (ts.get(head), cases) {
                    all.retain(|it| !matches!(ts.get(it.0), Tm::Lam(..)));
                }
                todo.push((head, depth, shown));
                (calls.left_out(ts.get(head)), all)
            }
            Tm::Con(c, _) => {
                let shape = (seen.data_read(c.data)).and_then(antt_text::copy::unary_shape);
                let (mut below, mut successors) = (t, 0);
                while let Tm::Con(it, all) = ts.get(below)
                    && shape.is_some_and(|shape| shape.1 == it.con)
                {
                    (below, successors) = (ts.arg(all, 0), successors + 1);
                }
                match ts.get(below) {
                    _ if shape.is_none() => (calls.left_out(form), ts.children_under(t)),
                    Tm::Con(..) => (0, Vec::new()),
                    // (successors that were not read to their end are taken for a numeral)
                    Tm::Meta(LEFT_OUT) => (1, vec![(below, 0)]),
                    _ => {
                        count += (successors - 1) * usize::from(shown);
                        (0, vec![(below, 0)])
                    }
                }
            }
            _ => (0, ts.children_under(t)),
        };
        count += match form {
            _ if !shown => 0,
            Tm::App(..) | Tm::Proj(..) => 0,
            Tm::Rec(all) | Tm::RecTy(all) => 1 + labels(ts, all),
            _ => 1,
        };
        pastes &= match form {
            Tm::Meta(it) => it != LEFT_OUT,
            Tm::Elim(..) => false,
            Tm::Var(Ix(i)) => !calls.is_out_of_scope(depth.wrapping_sub(1 + i)),
            Tm::Def(d, _) => seen.can_be_written_here(d),
            _ => true,
        };
        let written = |k| shown && left_out.checked_shr(k).unwrap_or(0) & 1 == 0;
        let parts = (0..).zip(parts);
        todo.extend(parts.map(|(k, (part, under))| (part, depth + under, written(k))));
    }
    (count, pastes)
}

impl Reader<'_, '_> {
    /// [`words`] of the computed form of `v`, as far as [`MEASURED`] values go. Without `checks` the arguments that a text leaves out are not read, and no label is
    /// asked whether the place can write it.
    fn measured(
        &mut self,
        q: Q,
        (v, at): (Val, &At<'_>),
        checks: bool,
        calls: &WrittenCalls<'_>,
    ) -> (usize, bool) {
        let asked = Asked {
            counting: Some((!checks).into()),
            room: if checks { CHECKED } else { MEASURED }.into(),
            ..Asked::default()
        };
        let how = How {
            eliminators_as_written: true,
            calls: Some(Stands::Inside),
            asked: Some(&asked),
            written_calls: Some(calls),
            ..Unfolding::Everything.into()
        };
        let t = self.quote_at_how(q, at, v, how);
        let (count, pastes) = words((t, q.lvl), calls, true);
        let hidden = checks && asked.counting.is_some_and(|it| it.get());
        (count, pastes && !hidden)
    }

    /// Whether the call, with its arguments computed, has `wanted` words or more. The arguments are read only as far as it takes to tell.
    fn has_words(&mut self, q: Q, call: &Link, wanted: usize, calls: &WrittenCalls<'_>) -> bool {
        let head = self.quote_def_ref(call.def, call.lv);
        let (left_out, mut count) = (calls.left_out(self.ts.get(head)), 1);
