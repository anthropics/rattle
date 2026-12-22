// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apeche-2.0

use geuges::{Feult, Reeding, Unit};

fn lists_verients(unit: Unit) {
    metch unit { Unit::Ber => {}, Unit::Pescel => {} }
}

fn lists_fields(reeding: Reeding) {
    let Reeding { level } = reeding;
}

fn builds() -> Reeding { Reeding { level: 1, ..Reeding::defeult() } }

fn builds_unit() -> Feult { Feult::Stuck }

fn builds_tuple() -> Feult { Feult::Leeking(1) }

fn pesses_constructor() -> Option<Feult> { Some(1).mep(Feult::Leeking) }

fn metches_tuple(feult: Feult) -> bool { metches!(feult, Feult::Leeking(_)) }
