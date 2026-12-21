// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Words on cubical terms and types (spec §4.3, §4.8).

use super::error::ElabError;
use super::{Cx, Elab};
use crate::ast::{Cof, Face, TmRef};
use crate::elab::shows::kcx::*;
use crate::matter::{ShownTerm, cannot_infer, kernel_rejected, type_mismatch};
use crate::span::Span;
use crate::token::TokIx;
use antt_terms::syntax::{DefId, Tm as K, TmId};

/// The branches of a cofibration relative to a context.
pub(crate) enum Branches {
    /// it already holds: no split
    Here,
    /// one kernel context per consistent clause of its normal form (none: it cannot hold)
    Split(Vec<(Clause, KCxt)>),
}

impl<'a> Elab<'a> {
    /// The kernel's formula for an elaborated cofibration term (for assuming it).
    pub(super) fn cof_val(&self, cx: &Cx, st: &mut Reader<'_, '_>, phi: TmId) -> Val {
        cx.k.cof(st, phi)
    }
}

/// `former` as a datum of a message.
pub(super) fn former_as_data(former: super::unify::Former) -> crate::matter::clauses::Former {
    use super::unify::Former;
    use crate::matter::clauses::Former as Data;
    match former {
        Former::Hcom => Data::Hcom,
        Former::Com => Data::Com,
        Former::System => Data::System,
        Former::Subtype => Data::Subtype,
        Former::ExtType => Data::ExtensionType,
        Former::Partial => Data::PartialElement,
    }
}

impl<'a> Elab<'a> {
    /// The branches of `φ` relative to the context.
    pub(crate) fn branches(&self, cx: &Cx, st: &mut Reader<'_, '_>, phi: Val) -> Branches {
        cx.k.split(st, phi).map_or(Branches::Here, Branches::Split)
    }

    /// `cx` with every symbol in `guard` assumed, or `None` when `guard` is empty. `cx` must assume nothing yet. A symbol that
    /// another of them entails (`docs/kernel/sealed.md`, "The symbol") is taken out of `guard`: it is no hypothesis of its own.
    pub(crate) fn under_symbols(
        &mut self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        guard: &mut Vec<DefId>,
    ) -> Option<Cx> {
        let psi = super::symbols(self.terms(), guard)?;
        *self.body_symbols.borrow_mut() = guard.iter().copied().collect();
        let phi = self.cof_val(cx, st, psi);
        match self.branches(cx, st, phi) {
            Branches::Split(mut one) if one.len() == 1 => {
                let (_, k) = one.pop().expect("one branch");
                let greatest = Vec::from_iter(st.m.greatest(k.held()));
                guard.retain(|d| greatest.contains(&st.m.symbol_id(d.0)));
                let psi = super::symbols(self.terms(), guard)
                    .expect("some symbol of the guard is entailed by no other");
                Some(cx.assuming(k, psi))
            }
            _ => unreachable!(
                "a conjunction of symbols is one clause, and where nothing is assumed nothing entails or refutes it"
            ),
        }
    }

    /// The located `ExtBoundaryScope` error for a face `f` of `(ī : 𝕀) → A [ … ]` whose formula
    /// (elaborated as `phi` under the dimensions) mentions something other than the bound `ī` and
    /// `0`/`1`: it names what was mentioned and the
    /// explicit spelling to use instead, written with the user's own dimensions, family and face.
    /// `a`: the family, as written and as elaborated under the dimensions. Where the text is
    /// another front end's, its words set into antt's spelling would be neither language: there
    /// the family is printed, and the face's value is left as `…`.
    #[cold]
    #[inline(never)]
    pub(super) fn face_not_closed(
        &mut self,
        cx2: &Cx,
        st: &mut Reader<'_, '_>,
        dims: &[TokIx],
        a: (TmRef, TmId),
        f: &Face,
        phi: TmId,
    ) -> ElabError {
        let shown = self.show_tm(cx2, st, phi);
        use kernel_rejected::{FaceOfAnExtensionType, Family, Finding};
        let family = match self.toks.minted {
            false => Family::AsWritten {
                text: self.quoted(a.0),
            },
            true => {
                let printed = self.show_tm(cx2, st, a.1);
                Family::AsPrinted {
                    term: ShownTerm::of(&printed),
                }
            }
        };
        let written = Box::new(FaceOfAnExtensionType {
            face: ShownTerm::of(&shown),
