// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Where conversion answered "different". A type mismatch shows its two types, and what they compute to. Where one of them cannot be computed within the display's steps, or the two
//! texts agree as far as they are printed, that tells nothing, so the two are compared once more, down to the pair at which they part. The same finds a definition with holes that a refusal turns on.

use super::{Cx, Elab};
pub(crate) use crate::elab::refused::*;
use crate::elab::shows::kcx::*;
use crate::session::NATIVE_MODULE_PREFIX;
use crate::values::refused::SHORT;
use antt_terms::globals::ItemRef;
use antt_terms::syntax::{Tm, TmId};
use antt_terms::trace::Read;

/// The most bytes of a side that is shown.
const READABLE: usize = 400;

/// The most steps in which a side is computed.
const STEPS: u64 = 200_000;

impl Elab<'_> {
    /// Walks `actual` and `expected` down to the pair at which they part (`values/refused.rs`); while something is open, to a short pair on the way.
    /// `types`: the expected and the found type as the refusal prints them. `None` if it says nothing of where they differ, or what it
    /// says cannot be printed in the refusal's terms.
    pub(crate) fn point_at_the_refusal(
        &self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        actual: Val,
        expected: Val,
        types: &[String; 2],
    ) -> Option<Option<Pointed>> {
        let (both, natives) = ([actual, expected], self.metas.natives().ops);
        match self.pointed(cx, st, both, types, natives)? {
            Ok(it) => Some(it),
            Err(()) => self.pointed(cx, st, both, types, &[])?.ok(),
        }
    }

    /// `natives`: the operations of which two calls around the pair may be shown in its place. `Err`: there are two such calls, and they cannot be shown.
    fn pointed(
        &self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        both: [Val; 2],
        types: &[String; 2],
        natives: &[antt_terms::syntax::DefId],
    ) -> Option<Result<Option<Pointed>, ()>> {
        let types_here = both.map(|v| st.solved(v));
        let (depth, whole) = (
            cx.k.lvl().0,
            crate::values::refused::Pair::new(Val::NONE, types_here),
        );
        let (pair, parted, [beneath_two_that_wait, for_good]) = match self.metas.anything_open() {
            true => {
                let it =
                    st.in_a_share(|st| st.a_short_part(depth, whole, (READABLE / 8, true)))??;
                (it.clone(), it.sides, [false; 2])
            }
            false => st.in_a_share(|st| st.refused_at(depth, types_here, natives))??,
        };
        let around = pair.sides != parted;
        if pair.in_the_cube {
            return Some(Ok(None));
        }
        let (mut under, [a, b]) = (cx.clone(), pair.sides);
        let bound = st.bound_on_the_way(&pair);
        for &(name, ty) in &bound {
            let name = st.name(name);
            under = under.bind_unwritten(st, name, ty);
        }
        // (beside two long types a side that no author writes is computed as far as it goes, and a long one if that shortens it)
        let long = crate::report::are_long(types);
        let sides = [a, b].map(|v| {
            if !long {
                return v;
            }
            let q = Q::new(under.k.lvl().0);
            let read = st.quote_as_a_graph(
                q.until(st.steps() + STEPS / 16),
                v,
                Unfolding::Nothing.into(),
            );
            let size = |t, most| super::termmap::size_at_most(self.terms(), t, most);
            let (written, most) = (self.could_be_written(read), STEPS as usize);
            let computed = |st: &mut Reader<'_, '_>| {
                let t = st.quote_in(q, v, Unfolding::Everything);
                let less = size(t, size(read, most).unwrap_or(most)).is_some();
                (less || !written).then(|| under.k.eval(st, t))
            };
            let wanted = !(written && size(read, SHORT).is_some());
            (wanted
                .then(|| st.broken_off_at(st.steps() + STEPS, computed))
                .flatten()
                .flatten())
            .unwrap_or(v)
        });
        let bound = Vec::from_iter(bound.iter().map(|it| it.1));
        let (mut beneath, mut beneath_said) = (String::new(), String::new());
        let mut unnamed = Vec::new();
        let shown = (!beneath_two_that_wait).then(|| {
            // (the binders' types are printed with the pair, by one assignment of names: a binder declared without a name gets one only once a print shows it)
            let ([(found, of_found), (wanted, of_wanted)], their_types) =
                self.shown_together_with(&under, st, [&sides[0], &sides[1]], &bound);
            if let Some((_, names)) = of_found.printed.first() {
                let given = &names.names[cx.k.lvl().0 as usize..];
                let shows = |of: &super::ShownMetas| {
                    (of.not_in_scope.iter()).any(|shown| given.contains(&shown.name))
                };
                // (where neither half shows one of the binders nothing is said: the pair can be pasted as it stands)
                if shows(&of_found) || shows(&of_wanted) {
                    // (one declared without a name, which no print shows, has none; one whose name is a reserved word is written as a text writes it, `«in»`)
                    let bare: Vec<std::borrow::Cow<'_, str>> = (given.iter())
                        .map(|name| match &**name {
                            "‹hidden›" => "_".into(),
                            name => crate::names::written(name),
                        })
                        .collect();
                    // Each type as the sentence spells a term, not by its plain print, which shows a stuck call as a raw eliminator. `None`: a type that
                    // cannot be pasted, being not written out, cut, or holding a mark or a definition that no text can name. Then the names alone,
                    // which a `λ` takes too.
                    // (`to_paste`: nor a variable of the place's own context that the text does not name there: `(x : M)` cannot be pasted where the clause passes
                    // `M` over. The sentence keeps such a type, which tells its reader what `x` is.)
                    let typed = |to_paste: bool| -> Option<Vec<String>> {
                        (bare.iter().zip(&their_types))
                            .map(|(name, shown)| {
                                let (t, ty) = shown.as_ref()?;
                                if to_paste
                                    && (names.not_in_scope_in(ty, &|_| None, &|_| None).iter())
                                        .any(|shown| !given.contains(&shown.name))
                                {
                                    return None;
                                }
                                let ty = crate::message::antt_syntax::part(ty);
                                // (every mark that a print can hold: for a name that the place cannot write, `‹private …›`; on a name, `x@1`, `_@0`)
                                let on_names = crate::report::marks_in(&ty);
                                let whole = !ty.contains(antt_text::print::CUT_MARKER)
                                    && !ty.contains('‹')
                                    && !on_names.hidden
                                    && !on_names.field;
                                (whole && self.names_what_a_text_can(*t))
                                    .then(|| format!("({name} : {ty})"))
                            })
                            .collect()
                    };
                    let joined = |typed: Option<Vec<String>>| match typed {
                        Some(typed) => typed.join(" "),
                        None => bare.join(" "),
                    };
                    beneath = joined(typed(true));
                    beneath_said = match joined(typed(false)) {
                        said if said.len() <= READABLE => said,
                        _ => bare.join(" "),
                    };
