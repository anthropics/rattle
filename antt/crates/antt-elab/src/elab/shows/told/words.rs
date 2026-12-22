





                AboutKind::Overlap { earlier, former },
                AboutKind::Overlap { earlier, former },
                AboutKind::TubeCap { r, binder, former },
                face,
                face,
                face,
                got,
                got,
                got,
                reason,
                reason,
                reason,
                Some(ty),
                Some(ty),
                ty,
                want,
                want,
                want,
            (
            (
            (
            (*binder, more) = (Some((j, name)), 1);
            (AboutKind::Ext { what }, face, Some(ty), got, want, reason)
            )
            )
            )
            ..
            ..
            ..
            ..
            ..
            [_, told] = t.meeting(face, *earlier);
            _,
            B::PartsDisagree { earlier, .. } | B::TextDiffersBetweenAlternatives { earlier, .. },
            crate::elab::termmap::shifted(t.el.terms(), it, 0, more),
            cx = cx.bind_id(t.st, name, t.el.binder_id(j), Val::INTERVAL);
            earlier,
            earlier,
            face,
            face,
            face,
            face,
            face,
            face_tm = crate::elab::termmap::shifted(t.el.terms(), face_tm, 0, 1);
            former: of,
            former: of,
            got,
            got,
            got,
            got,
            got,
            late_at_a_face(t, its, it.at);
            let (earlier, former) = (formula(t, earlier), former(of));
            let (earlier, former) = (formula(t, earlier), unify::Former::Partial);
            let (r, binder, former) = (t.val(start), None, former(of));
            let j = t.el.last_entry(&cx, t.st);
            let name = t.el.name(j);
            let what = super::said::meets(what).into();
            match $it { $($from::$name => <$to>::$name,)* $($more)* }
            pair,
            reason,
            ref reason,
            ref reason,
            ref reason,
            ref reason,
            ref reason,
            return ElabError::internal(super::span(it.at), *what);
            return None;
            return None;
            return None;
            start,
            t.failed_late(&pair.sides, it.at, EK::BoundaryMismatch, reason);
            t.failed_late(&pair.sides, it.at, EK::TypeMismatch, reason);
            t.st,
            ty,
            ty,
            ty,
            ty,
            ty,
            unwritten = t.innermost(&cx, *n);
            want,
            want,
            want,
            want,
            want,
            what,
        (
        ($from:ident, $to:ty, $it:expr, [$($name:ident),*] $($more:tt)*) => {
        (_, AboutKind::TubeCap { binder, .. }) if let Some(j) = t.binder_of_a_tube(at) => {
        (B::DiffersFromTheBoundaryOfItsExtensionType { unwritten: n, .. }, _) => {
        (EK::BoundaryMismatch, Some(about)),
        (under, problem),
        )
        ) => {
        .limited_by(met.map(super::said::limit))
        _ => None,
        _ => super::said::worded(t, it),
        _ => unreachable!("it did not wait"),
        _ => {}
        at,
        B::DiffersFromTheBoundaryOfItsExtensionType {
        B::DiffersFromTheFacesOfItsSubtype {
        B::PartsDisagree {
        B::TextDiffersBetweenAlternatives {
        B::TubeDoesNotStartAtTheCap {
        face: told,
        Former::Com => unify::Former::Com,
        Former::ExtensionType => unify::Former::ExtType,
        Former::Hcom => unify::Former::Hcom,
        Former::PartialElement => unify::Former::Partial,
        Former::Subtype => unify::Former::Subtype,
        Former::System => unify::Former::System,
        got: lhs,
        kind,
        Kind::KernelRejected(its) => EK::KernelRejected(same!(KernelKind, antt_terms::ErrorKind, its, [MetaInKernel, UnboundVariable, UnknownDefinition, LevelArity, LevelScope, LevelTooLarge, DuplicateDefinition, ExpectedType, ExpectedFunction, ExpectedRecord, InvalidRecordType, FieldMismatch, UnknownField, CannotInfer, TypeMismatch, NotYetSupported, InvalidSignature, UnknownData, ExpectedDataType, ConstructorArity, IndexMismatch, InvalidLiteral, Internal, ResourceLimit, ExpectedDimension, ExpectedCofibration, NotKan, BoundaryMismatch, ExpectedPath, ExtBoundaryScope, AnnotationMismatch, CofibrationNotEntailed, IllSorted, InvalidSeal, ExpectedVType, ExpectedComposite])),
        Kind::KernelRejected(KernelKind::ResourceLimit),
        Kind::ResourceLimit,
        let (cx, it) = (t.cx(it), t.tm(it));
        let it = t.tm(it);
        Matter::BoundaryMismatch(BoundaryMismatch::BoundaryConditionFailedAfterWaiting {
        Matter::BoundaryMismatch(its) if it.is_late() => {
        Matter::Internal(antt_tree::finding::Internal::Invariant { what }) => {
        Matter::KernelRejected(K::ElaborationMetALimit { met, .. }) => Some(*met),
        Matter::KernelRejected(K::RefusedByTheKernel { refused }) => refused.limit,
        Matter::TypeMismatch(TypeMismatch::ComparisonFailedAfterWaiting { pair, reason }) => {
        t.el.cof_val(&cx, t.st, it)
        t.why(reason, Some(got)),
        ty: ty.unwrap_or(Val::NONE),
        under.k.eval(
        unify::Problem::Value { ty, lhs, rhs },
        unwritten: unwritten.into(),
        want: rhs,
        why,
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
        } => (AboutKind::Sub, face, Some(ty), got, want, reason),
        } => {
        } => {
        } => {
        } => {
        }) => {
        };
    )
    );
    );
    ];
    ElabError::new(kind(it.kind()), super::span(it.at), said)
    let (kind, face, ty, got, want, reason) = match *it {
    let (mut cx, mut face_tm, mut kind) = (t.cx(face), t.tm(face), kind);
    let (mut told, mut unwritten, mut more) = (formula(t, face), Vec::new(), 0);
    let (problem, why) = (
    let (ty, lhs, rhs) = (ty.map(&mut there), there(got), there(want));
    let a_limit = [
    let about = unify::About {
    let former = |it| match it {
    let formula = |t: &mut Teller<'_, '_, '_, '_>, it| {
    let met = match &it.matter {
    let met = met.or(a_limit.contains(&it.kind()).then_some(Limit::Steps));
    let mut there = |it| {
    let said = format!("this is refused ({}){more}", it.code());
    let under = t.assuming(&cx, face_tm);
    macro_rules! same {
    match (it, &mut kind) {
    same!(Kind, EK, of, [Parse, Layout, ResourceLimit, NoModule, Scope, ImplicitRequired, ImplicitNotDetermined, CannotInfer, ExpectedFunctionType, ExpectedRecord, ExpectedType, ConstructorOfWrongType, TypeMismatch, BoundaryMismatch, LevelTooLarge, NumeralTooLarge, NotStrictlyPositive, NotASignature, NestedRecursion, DependsOnUnadmitted, NotYetSupported, Unsupported, NotExactSplit, OverlappingClauses, MissingCases, NotStructural, ConstructorArity, ExpectedDataType, UnreachableClause, IndexEquationNotSolved, ClauseNotConfirmed, ScrutineeInCase, RewriteNoOccurrence, RewriteMotiveIllTyped, RewriteUndetermined, RewriteNeedsPath, RewriteIntoPretype, TacticRefused, NoProofFound, Internal]
    Some(match &it.matter {
    t.has_failed(
    use antt_tree::finding::{KernelKind, KernelRejected as K, Kind, Limit};
    use antt_tree::finding::{KernelKind, Kind};
    use BoundaryMismatch as B;
    }
    }
    })
    };
    };
    };
    };
    };
    };
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Each finding of the core's in words.
/// By its kind, code and place, and the limit that it met.
/// None: handed to the horizon.
fn late_at_a_face(t: &mut Teller<'_, '_, '_, '_>, it: &BoundaryMismatch, at: Place) {
pub(crate) fn kind(of: antt_tree::finding::Kind) -> EK {
pub(crate) fn plainly(it: &Finding, more: &str) -> ElabError {
pub(super) fn worded(t: &mut Teller<'_, '_, '_, '_>, it: &Finding) -> Option<ElabError> {
use antt_tree::finding::parts::Former;
use antt_tree::finding::{BoundaryMismatch, Finding, Matter, TypeMismatch};
use antt_tree::Place;
use crate::elab::shows::error::{ElabError, ElabErrorKind as EK};
use crate::elab::shows::kcx::*;
use crate::elab::shows::unify::{self, AboutKind};
use super::Teller;
}
}
}
}
