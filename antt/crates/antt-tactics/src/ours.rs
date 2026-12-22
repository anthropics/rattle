







            tc.by_spelling(|tc| $tactic::$tactic(tc, given $(, $flag)?))
        .chain(grind::FOR_PROPOSITIONS.map(String::from))
        .into_iter()
        pub fn $tactic(tc: &mut Tc, given: Given $(, $flag: bool)?) -> Res<Made> {
        }
    ($($tactic:ident($($flag:ident)?)),*) => {$(
    )*};
    let levels = hlevel::LEVELS.map(|it| format!("Prim.Derive.{it}"));
    levels
    pub use super::hlevel::{leads::Leading as _, shape::Shapes as _};
    pub use super::rw::{Conditions as _, open::Opens as _};
    pub use super::search::{fit::Records as _, seeker::Formers as _};
    pub use super::simp::{Closes as _, apply::Applies as _, rounds::Carries as _};
    pub use super::{iff::Converses as _, omega::kit::Numerals as _, rules::ReadsRules as _};
// (each tactic's public entry runs in `Tc::by_spelling`)
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! antt's own tactics. They get what a plug-in's tactic gets: `tests/calls.rs` compiles these files as a crate of its own,
//! so all that they name of the rest is public.
/// The prelude's lemmas that tactics name by themselves, beside the theorems of arithmetic.
/// What these files add to the handle.
by_spelling!(assumption(), cc(), grind(ground), grw(), hlevel());
by_spelling!(omega(), reify(), rw(back), search(), simp());
macro_rules! by_spelling {
pub fn lemmas_named() -> impl Iterator<Item = String> {
pub use {grind::OPTIONS as OF_GRIND, search::OPTIONS as OF_SEARCH};
pub(crate) mod added {
pub(crate) mod assumption;
pub(crate) mod cc;
pub(crate) mod fields;
pub(crate) mod grind;
pub(crate) mod grw;
pub(crate) mod hlevel;
pub(crate) mod iff;
pub(crate) mod int;
pub(crate) mod linear;
pub(crate) mod omega;
pub(crate) mod reify;
pub(crate) mod rules;
pub(crate) mod rw;
pub(crate) mod search;
pub(crate) mod simp;
use crate::{Given, Made, Res, Tc};
}
}
}
