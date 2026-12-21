


            (sort.formation_ty, levels)
            let sort = seen.data_read(s.data)?.sorts.get(s.sort as usize)?;
        _ => return None,
        _ => Some((ty, levels)),
        Tm::DataTy(s, levels) => {
        Tm::Def(d, levels) => (seen.def_read(d)?.ty, levels),
        Tm::RecordTy(r, levels) => (seen.record_read(r)?.formation_ty, levels),
        Tm::SubTy(base, ..) => Some((base, levels)),
        }
    // (a sealed constant's type stands under its seal)
    let (ty, levels) = match ts.get(head) {
    let ts = seen.terms();
    match ts.get(ty) {
    }
    };
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The declared type of a head, for what is shown.
/// The declared type of `head`, a definition or a type former, and its level arguments.
pub(crate) fn declared_type(seen: Seen<'_>, head: TmId) -> Option<(TmId, LevelArgs)> {
use antt_terms::syntax::{LevelArgs, Tm, TmId};
use super::seen::Seen;
}
