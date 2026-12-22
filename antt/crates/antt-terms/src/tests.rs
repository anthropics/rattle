





            g: Globals::with_limits(LIMITS),
        B {
        let grant = crate::trust::TrustedAdmission::granted_by_the_user();
        let load = self.g.begin_checking(&[&item]);
        let said = load.worker(LIMITS.stack).admit_trusted(grant, item);
        said.expect("in scope");
        self.g.finish_checking(load);
        self.g.terms()
        self.t().add(Tm::Con(c, self.t().args(args)))
        self.t().add(Tm::Type(self.t().level(Level::constant(n))))
        }
    fn con(&self, c: ConRef, args: &[TmId]) -> TmId {
    fn new() -> B {
    fn on_trust(&mut self, item: PreparedItem) {
    fn t(&self) -> &Terms {
    fn ty(&self, n: u32) -> TmId {
    g: Globals,
    }
    }
    }
    }
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Tests that look at what the crate keeps to itself. No kernel is behind these sessions: the doors are tested in antt-text's `tests/doors`.
const LIMITS: crate::store::Limits = crate::store::Limits::on(crate::StackBudget::UNLIMITED);
impl B {
mod a_draft_names_older_things;
mod derivation;
mod ids_end;
mod walks;
struct B {
use crate::globals::{Globals, PreparedItem};
use crate::level::Level;
use crate::syntax::{ConRef, Terms, Tm, TmId};
}
}
