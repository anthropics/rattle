














            asked,
            asked,
            asked,
            by,
            limit,
            meta,
            sort,
            stage,
            stage: None,
            under,
            under: None,
            values,
            values,
            wanted,
        Asking {
        by: asked,
        Inner::Internal(fault) => Why::Internal(fault.asked_by(asked)),
        Inner::Limit(limit) => Why::Limit {
        Inner::RefusedOutside => Why::RefusedOutside,
        Inner::RestsOn { sort, wanted } => Why::RestsOn {
        Inner::WaitsOn(meta) => Why::WaitsOn {
        stage,
        Stop(())
        Stopped(Inner::Internal(fault))
        Stopped(Inner::Limit(limit))
        Stopped(Inner::RefusedOutside)
        Stopped(Inner::RestsOn { sort, wanted })
        Stopped(Inner::WaitsOn(meta))
        under,
        values,
        }
        },
        },
        },
    /// "passes through and is no variant" (18.3).
    /// (18.6, D3).
    /// A derived definition was wanted of a declaration whose derived definitions were refused
    /// A judgment is blocked on a metavariable (2.11, 16.3).
    /// A limit of the task was met (18.5).
    /// A rule's premise, asked of these values, outside section 13.
    /// antt's own failure (18.4).
    /// At a face check (14.5), the face: the values are typed under it alone.
    /// check (9.7, 13.6). The refusal is the elaborator's own and stays with the implementation; it
    /// In section 13, the stage at work.
    /// The elaborator has refused something outside this crate: a clause's body that does not
    /// The one maker. This crate never calls it (19.7: "The crate itself makes no `Stop`").
    /// The rule and the premise that was being asked.
    /// The values asked about.
    _stop: Stop,
    answer.map_err(|stop| finish(s, stop, asking(), label.clone(), at))
    answer: Ask<R>,
    asking: Asking<S::T>,
    asking: impl FnOnce() -> Asking<S::T>,
    at: At<S>,
    at: At<S>,
    Failed::new(why, label, at, here)
    Internal(Fault<T>),
    label: &Label<S::T>,
    label: Label<S::T>,
    let Asking {
    let here = s.here();
    let why = match s.first_stop().0 {
    Limit(T::Limit),
    pub by: Asked,
    pub fn internal(fault: Fault<T>) -> Self {
    pub fn limit(limit: T::Limit) -> Self {
    pub fn made_by_the_implementation() -> Stop {
    pub fn of(by: Asked, values: Vec<Typed<T::V>>) -> Asking<T> {
    pub fn refused_outside() -> Self {
    pub fn rests_on(sort: T::Sort, wanted: Derived<T>) -> Self {
    pub fn waits_on(meta: T::Meta) -> Self {
    pub stage: Option<Stage>,
    pub under: Option<T::Cof>,
    pub values: Vec<Typed<T::V>>,
    RefusedOutside,
    RestsOn { sort: T::Sort, wanted: Derived<T> },
    s: &mut S,
    s: &mut S,
    WaitsOn(T::Meta),
    }
    }
    }
    }
    }
    }
    }
    } = asking;
    };
) -> FailedOf<S> {
) -> Result<R, FailedOf<S>> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//!
//!
//! ([`crate::rec::serve`]) on an instance of its own, which the elaborator makes at the call's place
//! **One stop can be forgotten, and the implementation alone forgets it** (16.6 (b)): in a declaration in
//! **Stickiness is of one instance of [`Sem`].** A match runs on one instance. A call is served
//! [`finish`] reports the first stop whatever it is handed. That is L2 of 18.5 and 16.3's "the
//! A judgment that meets a limit, rests on something unadmitted, waits on a metavariable or finds
//! antt's own fault does not answer: it *stops*. [`Stop`] is a bare token, with one maker, for the
//! call opaque (16.6 (c)). Only what [`Sem::body`] finally answers stops the match.
//! forgotten likewise, and the face is not met. A face check alone: every deciding judgment that
//! implementation, and no observer. The stop's data lies with the implementation, which remembers
//! inside a body, with a stop state of its own. So a wait there ends that one call of `serve` and not
//! Stops are sticky (19.7).
//! that caught a stop and went another road would get nowhere: it can ask nothing more, and
//! the first stop of a match and answers every later [`crate::sem::Ask`] with a stop again. So code
//! the match (11.8's last paragraph; 16.3): the elaborator postpones the call, and calls `serve` afresh
//! the tree goes on ([`Sem::a_face_check_waits`]); where the two differ whatever fills the hole, the wait is
//! waits on a hole still refuses, and a face check that says no still refuses.
//! when the metavariable is solved, at the latest when the leaf closes (9.7); on a hole it leaves the
//! whole match waits", by construction.
//! whose text a hole is written, the conversion of a face check (14.5) that WAITS is noted as owed, and
///
///
/// [`finish`] at the place of the question: an answer passes, a stop becomes the refusal.
/// for the rule that asked, and comes from the implementation without one, gets it here.
/// it stands, so that [`Sem::here`] is the context of that place, and hands it the rule and the
/// observer.
/// premise, the values asked about, the label as it then is, and the span. A fault that has a place
/// That a judgment stopped. It says nothing more; `?` is its only use.
/// The answer comes first among the arguments, so that `settle(s.sort(ty), s, …)` borrows `s`
/// The five makers, for the implementation.
/// The implementation does not know which rule was asking. So the code that asked calls this where
/// Turns a stop into section 18's `Limit`, `RestsOn`, `WaitsOn`, `Internal` or `RefusedOutside`.
/// twice in turn and not at once. `asking` is a closure, since it is wanted only at a stop.
/// What only the asking code knows of a stop (19.7).
/// What stopped the match (19.7). Its inside is private to this module: [`finish`] is its one
enum Inner<T: Types> {
impl Stop {
impl<T: Types> Asking<T> {
impl<T: Types> Stopped<T> {
pub fn finish<S: Sem>(
pub fn settle<S: Sem, R>(
pub struct Asking<T: Types> {
pub struct Stop(());
pub struct Stopped<T: Types>(Inner<T>);
use crate::sem::{Ask, Asked, At, Derived, Sem, Stage, Typed, Types};
use crate::state::Label;
use crate::why::{Failed, FailedOf, Fault, Why};
}
}
}
}
}
}
}
