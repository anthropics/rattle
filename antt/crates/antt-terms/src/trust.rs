




        self == Admission::Trusted
        TrustedAdmission(())
    #[default]
    #[must_use]
    /// `crates/`, tests aside.
    /// `devloop.sh` ("trusted admission is granted in three places") trips on a fourth call under
    /// `globals::DefBody::Assumed`, as `Globals::trust_report` does: a definition with no body that
    /// A definition admitted by its TYPE alone (`Globals::add_assumed_definition`): this session's
    /// against it; it is an assumption. (To find every assumption go by the body field,
    /// and small, no metavariable — refused otherwise, as a check refuses them). What it did
    /// Built in, or checked by the kernel in this session: a definition's body against its type, a data or
    /// for. A later item checked against an ill-typed trusted one can meet a state that a kernel rules
    /// Installed without a check, under a [`TrustedAdmission`]. What this crate did: closed
    /// kernel checked that the type is a type, and there is NO body, so nothing was checked
    /// not: type anything — not the type's sort, not the body against the
    /// out for checked terms (an application of a non-function, say).
    /// record declaration whole.
    /// signature's shape (or refused it), required its names to be free, ran its SCOPE pass over
    /// The grant. Call this where the user's request for it is in hand and nowhere else;
    /// the item's block of terms, derived a data declaration's content from its
    /// the item's own terms (bound indices, known items at their level arity, levels in scope
    /// type, not the signature or its boundaries. That the terms are well
    /// typed is what an earlier run's check, as recorded in the artifact or record they came from, vouches
    /// was installed on trust reads [`Admission::Trusted`] here.)
    Assumed,
    Checked,
    pub fn granted_by_the_user() -> TrustedAdmission {
    pub fn is_trusted(self) -> bool {
    Trusted,
    }
    }
#[derive(Clone, Copy, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! ([`crate::Globals::admitted_on_trust`]).
//! `antt check --no-cache` admits nothing this way.
//! A check runs with the cache or without it; forged
//! Admission on trust: the one way a prepared item enters a session WITHOUT the kernel checking
//! can make the grant where that step does not look.) And every installed item records HOW it
//! check a cache is to ask for this. (A `devloop.sh` step
//! constructed in three places under antt's `crates/`: antt-elab's `artifact::cache_grant`, which that
//! crate's artifact loader and record installer call, and where antt-elab and antt-core put `antt-judge` behind a session ([`crate::Globals::before`]). A caller of antt-elab hands over no grant: to give a
//! DIR` any unchanged module of the project's own — and of a declaration group
//! entered the session ([`Admission`]), so a report can say of each item whether this run's
//! fails if the constructor is called anywhere else there: a tripwire, not a proof; code elsewhere
//! holds, which this build wrote when it last checked them, instead of being checked again.
//! installed from its module's record pack, are installed on the verdicts that artifact or record
//! it. It exists for `antt check`'s cache (docs/packaging.md §4.3a), by which the
//! kernel checked it, and the session counts the items it took on trust
//! kernel items of a module loaded from its checked artifact — an import's, or under `antt check
//! or corrupted `oantt` files are not guarded against.
//! Two things make that trusted base visible. The permission to admit without checking is a
//! VALUE, [`TrustedAdmission`], which this crate's door asks of its caller. Tests aside it is
/// ([`crate::globals::Worker::admit_trusted`]). Holding one is the whole of that permission, so
/// antt constructs it only where a check takes something from the cache that it was given, and to let `antt-judge` decide. A front end in another crate
/// How an installed item entered its session.
/// that constructs one is responsible for it. `Copy`: one grant covers every artifact and record of
/// The grant to admit prepared items without checking them
/// the run.
impl Admission {
impl TrustedAdmission {
pub enum Admission {
pub struct TrustedAdmission(());
}
}
}
