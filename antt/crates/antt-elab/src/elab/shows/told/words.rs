// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Each finding of the core's in words.

use super::Teller;
use crate::elab::shows::error::{ElabError, ElabErrorKind as EK};
use crate::elab::shows::kcx::*;
use crate::elab::shows::unify::{self, AboutKind};
use antt_tree::Place;
use antt_tree::finding::parts::Former;
use antt_tree::finding::{BoundaryMismatch, Finding, Matter, TypeMismatch};

/// None: handed to the horizon.
pub(super) fn worded(t: &mut Teller<'_, '_, '_, '_>, it: &Finding) -> Option<ElabError> {
    Some(match &it.matter {
        Matter::TypeMismatch(TypeMismatch::ComparisonFailedAfterWaiting { pair, reason }) => {
            t.failed_late(&pair.sides, it.at, EK::TypeMismatch, reason);
            return None;
        }
        Matter::BoundaryMismatch(BoundaryMismatch::BoundaryConditionFailedAfterWaiting {
            pair,
            reason,
        }) => {
            t.failed_late(&pair.sides, it.at, EK::BoundaryMismatch, reason);
            return None;
        }
        Matter::BoundaryMismatch(its) if it.is_late() => {
            late_at_a_face(t, its, it.at);
            return None;
        }
        _ => super::said::worded(t, it),
    })
}

fn late_at_a_face(t: &mut Teller<'_, '_, '_, '_>, it: &BoundaryMismatch, at: Place) {
    use BoundaryMismatch as B;
    let former = |it| match it {
        Former::Com => unify::Former::Com,
        Former::ExtensionType => unify::Former::ExtType,
        Former::Hcom => unify::Former::Hcom,
        Former::PartialElement => unify::Former::Partial,
        Former::Subtype => unify::Former::Subtype,
        Former::System => unify::Former::System,
    };
    let formula = |t: &mut Teller<'_, '_, '_, '_>, it| {
        let (cx, it) = (t.cx(it), t.tm(it));
        t.el.cof_val(&cx, t.st, it)
    };
    let (kind, face, ty, got, want, reason) = match *it {
        B::DiffersFromTheBoundaryOfItsExtensionType {
            face,
            what,
            ty,
            got,
            want,
            ref reason,
            ..
        } => {
            let what = super::said::meets(what).into();
            (AboutKind::Ext { what }, face, Some(ty), got, want, reason)
        }
        B::DiffersFromTheFacesOfItsSubtype {
            face,
            ty,
            got,
            want,
            ref reason,
            ..
        } => (AboutKind::Sub, face, Some(ty), got, want, reason),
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
            let (earlier, former) = (formula(t, earlier), former(of));
            (
                AboutKind::Overlap { earlier, former },
                face,
                ty,
                got,
                want,
                reason,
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
            let (earlier, former) = (formula(t, earlier), unify::Former::Partial);
            (
                AboutKind::Overlap { earlier, former },
                face,
                Some(ty),
                got,
                want,
                reason,
