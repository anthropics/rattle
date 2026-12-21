// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Admission on trust: the one way a prepared item enters a session WITHOUT the kernel checking
//! it. It exists for `antt check`'s cache (docs/packaging.md §4.3a), by which the
//! kernel items of a module loaded from its checked artifact — an import's, or under `antt check
//! DIR` any unchanged module of the project's own — and of a declaration group
//! installed from its module's record pack, are installed on the verdicts that artifact or record
//! holds, which this build wrote when it last checked them, instead of being checked again.
//! A check runs with the cache or without it; forged
//! or corrupted `oantt` files are not guarded against.
//! `antt check --no-cache` admits nothing this way.
//!
//! Two things make that trusted base visible. The permission to admit without checking is a
//! VALUE, [`TrustedAdmission`], which this crate's door asks of its caller. Tests aside it is
//! constructed in three places under antt's `crates/`: antt-elab's `artifact::cache_grant`, which that
//! crate's artifact loader and record installer call, and where antt-elab and antt-core put `antt-judge` behind a session ([`crate::Globals::before`]). A caller of antt-elab hands over no grant: to give a
//! check a cache is to ask for this. (A `devloop.sh` step
//! fails if the constructor is called anywhere else there: a tripwire, not a proof; code elsewhere
//! can make the grant where that step does not look.) And every installed item records HOW it
//! entered the session ([`Admission`]), so a report can say of each item whether this run's
//! kernel checked it, and the session counts the items it took on trust
//! ([`crate::Globals::admitted_on_trust`]).

/// The grant to admit prepared items without checking them
/// ([`crate::globals::Worker::admit_trusted`]). Holding one is the whole of that permission, so
/// antt constructs it only where a check takes something from the cache that it was given, and to let `antt-judge` decide. A front end in another crate
/// that constructs one is responsible for it. `Copy`: one grant covers every artifact and record of
/// the run.
#[derive(Clone, Copy, Debug)]
pub struct TrustedAdmission(());

impl TrustedAdmission {
    /// The grant. Call this where the user's request for it is in hand and nowhere else;
    /// `devloop.sh` ("trusted admission is granted in three places") trips on a fourth call under
    /// `crates/`, tests aside.
    #[must_use]
