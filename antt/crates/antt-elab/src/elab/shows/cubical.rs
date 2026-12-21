













                        actual,
                        actual,
                        expected,
                        expected,
                        reason,
                        reason,
                    .expect("some symbol of the guard is entailed by no other");
                    cannot_infer::Finding::TcoeMayBeginElsewhere {
                    term: ShownTerm::of(&printed),
                    type_mismatch::Finding::TcoeBeginsElsewhere {
                    }
                    }
                "a conjunction of symbols is one clause, and where nothing is assumed nothing entails or refutes it"
                .and_then(|ix| cx2.k.lookup(st, ix.0))
                .map(|b| self.terms().name_str(b.name).to_string());
                after_a_forall: cof_has_forall(&f.cof),
                false => why.finds(uspan, |reason| {
                Family::AsPrinted {
                guard.retain(|d| greatest.contains(&st.m.symbol_id(d.0)));
                let (_, k) = one.pop().expect("one branch");
                let greatest = Vec::from_iter(st.m.greatest(k.held()));
                let printed = self.show_tm(cx2, st, a.1);
                let psi = super::symbols(self.terms(), guard)
                outer: outer.map(|outer| self.named_bare(&outer, None)),
                Some(cx.assuming(k, psi))
                text: self.quoted(a.0),
                true => why.finds(uspan, |reason| {
                written,
                }
                }),
                }),
            ),
            // the outer dimension's name (`phi` has any `∀` already eliminated, so what it mentions is what the face depends on)
            _ => unreachable!(
            _ => {}
            body: self.quoted(f.body),
            Branches::Split(mut one) if one.len() == 1 => {
            dimensions: dims.iter().map(|d| self.named_at(*d)).collect(),
            face: ShownTerm::of(&shown),
            false => Family::AsWritten {
            family,
            Finding::FaceMentionsACofibrationVariable { written }
            Finding::FaceMentionsAnOuterDimension {
            K::CofEq(a, b) | K::CofAnd(a, b) | K::CofOr(a, b) => todo.extend([b, a]),
            K::Var(Ix(i)) if i >= n => return Some(Ix(i)),
            let (actual, expected) = (ShownTerm::of(&has), ShownTerm::of(&wants));
            let arity = u32::try_from(dims.len()).expect("fits");
            let outer = outer_dim(self.terms(), phi, arity)
            let refusal = match differs {
            None => self.whose(&in_text_order).into(),
            refusal.with_sides(Some(wants.clone()), Some(has.clone()))
            self.show_two_vals_metas(cx, st, &u_ty, &starts);
            Some(e) => self.because_and_whose(e, &in_text_order),
            true => {
            }
            }
            }
            },
            };
        &mut self,
        &mut self,
        &self,
        *self.body_symbols.borrow_mut() = guard.iter().copied().collect();
        // (0 = 1 ∧ 1 = 5) ∨ (4 = 0 ∧ 3 = 6), under two binders
        [u_ty, starts]: [Val; 2],
        a: (TmRef, TmId),
        assert_eq!(super::outer_dim(&ts, phi, 2), Some(Ix(5)));
        assert_eq!(super::outer_dim(&ts, phi, 7), None);
        assert_eq!(super::outer_dim(&ts, right, 2), Some(Ix(4)));
        cx.k.cof(st, phi)
        cx.k.split(st, phi).map_or(Branches::Here, Branches::Split)
        cx2: &Cx,
        cx: &Cx,
        cx: &Cx,
        dims: &[TokIx],
        e: Option<super::unify::UnifyError>,
        ElabError::of(f.cof_span, finding)
        f: &Face,
        Former::Com => Data::Com,
        Former::ExtType => Data::ExtensionType,
        Former::Hcom => Data::Hcom,
        Former::Partial => Data::PartialElement,
        Former::Subtype => Data::Subtype,
        Former::System => Data::System,
        guard: &mut Vec<DefId>,
        in_text_order.extend(more);
        let [(has, mut in_text_order), (wants, more)] =
        let compared = (None, [u_ty, starts]);
        let differs = e.is_some();
        let eq = |i, j| ts.add(K::CofEq(v(i), v(j)));
        let family = match self.toks.minted {
        let finding = if cof_has_var(&f.cof) {
        let left = ts.add(K::CofAnd(eq(0, 1), eq(1, 5)));
        let phi = self.cof_val(cx, st, psi);
        let phi = ts.add(K::CofOr(left, right));
        let psi = super::symbols(self.terms(), guard)?;
        let right = ts.add(K::CofAnd(eq(4, 0), eq(3, 6)));
        let shown = self.show_tm(cx2, st, phi);
        let ts = Terms::new();
        let v = |i| ts.add(K::Var(Ix(i)));
        let why = match &e {
        let written = Box::new(FaceOfAnExtensionType {
        match self.branches(cx, st, phi) {
        match ts.get(phi) {
        phi: TmId,
        self.noting_what_has_holes(cx, st, &in_text_order, compared, why, |why| {
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        use kernel_rejected::{FaceOfAnExtensionType, Family, Finding};
        uspan: Span,
        }
        }
        } else {
        })
        });
        };
        };
        };
    #[cold]
    #[cold]
    #[inline(never)]
    #[inline(never)]
    #[test]
    ) -> ElabError {
    ) -> ElabError {
    ) -> Option<Cx> {
    /// (elaborated as `phi` under the dimensions) mentions something other than the bound `ī` and
    /// `0`/`1`: it names what was mentioned and the
    /// `a`: the family, as written and as elaborated under the dimensions. Where the text is
    /// `cx` with every symbol in `guard` assumed, or `None` when `guard` is empty. `cx` must assume nothing yet. A symbol that
    /// another front end's, its words set into antt's spelling would be neither language: there
    /// another of them entails (`docs/kernel/sealed.md`, "The symbol") is taken out of `guard`: it is no hypothesis of its own.
    /// explicit spelling to use instead, written with the user's own dimensions, family and face.
    /// it already holds: no split
    /// one kernel context per consistent clause of its normal form (none: it cannot hold)
    /// The branches of `φ` relative to the context.
    /// the family is printed, and the face's value is left as `…`.
    /// The kernel's formula for an elaborated cofibration term (for assuming it).
    /// The leftmost variable bound outside the `n` binders, through connectives in one another.
    /// The located `ExtBoundaryScope` error for a face `f` of `(ī : 𝕀) → A [ … ]` whose formula
    /// What a `tcoe` moves, at `uspan`, has the type `u_ty`, and its line begins at `starts`. `e`: how the two differ; none: whether they do is not determined yet. (Out of line.)
    c.any(|c| matches!(c, Cof::Forall(..)))
    c.any(|c| matches!(c, Cof::Var(_)))
    fn the_first_outer_dimension_is_the_leftmost() {
    Here,
    let mut todo = vec![phi];
    match former {
    None
    pub(crate) fn branches(&self, cx: &Cx, st: &mut Reader<'_, '_>, phi: Val) -> Branches {
    pub(crate) fn under_symbols(
    pub(super) fn cof_val(&self, cx: &Cx, st: &mut Reader<'_, '_>, phi: TmId) -> Val {
    pub(super) fn face_not_closed(
    pub(super) fn tcoe_begins_elsewhere(
    Split(Vec<(Clause, KCxt)>),
    use antt_terms::syntax::Ix;
    use antt_terms::syntax::{Ix, Terms, Tm as K};
    use crate::matter::clauses::Former as Data;
    use super::unify::Former;
    while let Some(phi) = todo.pop() {
    }
    }
    }
    }
    }
    }
    }
    }
#[cfg(test)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Words on cubical terms and types (spec §4.3, §4.8).
/// `former` as a datum of a message.
/// The branches of a cofibration relative to a context.
/// The first interval variable of the cofibration term `phi` (under `n` binders) bound outside
/// them, as an index at `phi`'s depth.
/// Whether a surface cofibration contains a `∀`.
/// Whether a surface cofibration mentions a cofibration variable anywhere.
fn cof_has_forall(c: &Cof) -> bool {
fn cof_has_var(c: &Cof) -> bool {
fn outer_dim(ts: &antt_terms::syntax::Terms, phi: TmId, n: u32) -> Option<antt_terms::syntax::Ix> {
impl<'a> Elab<'a> {
impl<'a> Elab<'a> {
mod outer_dim_tests {
pub(crate) enum Branches {
pub(super) fn former_as_data(former: super::unify::Former) -> crate::matter::clauses::Former {
use antt_terms::syntax::{DefId, Tm as K, TmId};
use crate::ast::{Cof, Face, TmRef};
use crate::elab::shows::kcx::*;
use crate::matter::{ShownTerm, cannot_infer, kernel_rejected, type_mismatch};
use crate::span::Span;
use crate::token::TokIx;
use super::error::ElabError;
use super::{Cx, Elab};
}
}
}
}
}
}
}
}
