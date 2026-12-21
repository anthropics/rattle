// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The declared type of a head, for what is shown.

use super::seen::Seen;
use antt_terms::syntax::{LevelArgs, Tm, TmId};

/// The declared type of `head`, a definition or a type former, and its level arguments.
pub(crate) fn declared_type(seen: Seen<'_>, head: TmId) -> Option<(TmId, LevelArgs)> {
    let ts = seen.terms();
    let (ty, levels) = match ts.get(head) {
        Tm::Def(d, levels) => (seen.def_read(d)?.ty, levels),
