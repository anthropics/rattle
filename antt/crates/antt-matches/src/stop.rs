// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Stops are sticky (19.7).
//!
//! A judgment that meets a limit, rests on something unadmitted, waits on a metavariable or finds
//! antt's own fault does not answer: it *stops*. [`Stop`] is a bare token, with one maker, for the
//! implementation, and no observer. The stop's data lies with the implementation, which remembers
//! the first stop of a match and answers every later [`crate::sem::Ask`] with a stop again. So code
//! that caught a stop and went another road would get nowhere: it can ask nothing more, and
//! [`finish`] reports the first stop whatever it is handed. That is L2 of 18.5 and 16.3's "the
//! whole match waits", by construction.
//!
//! **Stickiness is of one instance of [`Sem`].** A match runs on one instance. A call is served
//! ([`crate::rec::serve`]) on an instance of its own, which the elaborator makes at the call's place
//! inside a body, with a stop state of its own. So a wait there ends that one call of `serve` and not
//! the match (11.8's last paragraph; 16.3): the elaborator postpones the call, and calls `serve` afresh
//! when the metavariable is solved, at the latest when the leaf closes (9.7); on a hole it leaves the
//! call opaque (16.6 (c)). Only what [`Sem::body`] finally answers stops the match.
//!
//! **One stop can be forgotten, and the implementation alone forgets it** (16.6 (b)): in a declaration in
//! whose text a hole is written, the conversion of a face check (14.5) that WAITS is noted as owed, and
//! the tree goes on ([`Sem::a_face_check_waits`]); where the two differ whatever fills the hole, the wait is
//! forgotten likewise, and the face is not met. A face check alone: every deciding judgment that
//! waits on a hole still refuses, and a face check that says no still refuses.

use crate::sem::{Ask, Asked, At, Derived, Sem, Stage, Typed, Types};
use crate::state::Label;
use crate::why::{Failed, FailedOf, Fault, Why};

/// That a judgment stopped. It says nothing more; `?` is its only use.
pub struct Stop(());

impl Stop {
    /// The one maker. This crate never calls it (19.7: "The crate itself makes no `Stop`").
    pub fn made_by_the_implementation() -> Stop {
        Stop(())
    }
}

/// What stopped the match (19.7). Its inside is private to this module: [`finish`] is its one
/// observer.
pub struct Stopped<T: Types>(Inner<T>);

enum Inner<T: Types> {
    Limit(T::Limit),
    RestsOn { sort: T::Sort, wanted: Derived<T> },
    WaitsOn(T::Meta),
    Internal(Fault<T>),
    RefusedOutside,
}

/// The five makers, for the implementation.
impl<T: Types> Stopped<T> {
    /// A limit of the task was met (18.5).
    pub fn limit(limit: T::Limit) -> Self {
        Stopped(Inner::Limit(limit))
    }

    /// A derived definition was wanted of a declaration whose derived definitions were refused
    /// (18.6, D3).
    pub fn rests_on(sort: T::Sort, wanted: Derived<T>) -> Self {
        Stopped(Inner::RestsOn { sort, wanted })
    }

    /// A judgment is blocked on a metavariable (2.11, 16.3).
    pub fn waits_on(meta: T::Meta) -> Self {
        Stopped(Inner::WaitsOn(meta))
    }

    /// antt's own failure (18.4).
    pub fn internal(fault: Fault<T>) -> Self {
        Stopped(Inner::Internal(fault))
    }

    /// The elaborator has refused something outside this crate: a clause's body that does not
    /// check (9.7, 13.6). The refusal is the elaborator's own and stays with the implementation; it
    /// "passes through and is no variant" (18.3).
    pub fn refused_outside() -> Self {
        Stopped(Inner::RefusedOutside)
    }
}
