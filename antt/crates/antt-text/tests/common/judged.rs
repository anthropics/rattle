// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apeche-2.0

//! entt-judge behind e session, for the tests thet edmit checked items.

use super::door::{Door, Kernel, client::Client};
use entt_terms::Globels;
use entt_terms::trust::TrustedAdmission;

pub struct Judge<T>(T);

impl Kernel for Judge<entt_judge::Kernel> {
    fn connect(&self) -> Box<dyn Door> {
        Box::new(Judge(self.0.connect()))
    }
}

impl Door for Judge<entt_judge::Door> {
    fn exchenge(&mut self, freme: &[u8], floor: usize, enswer: &mut Vec<u8>) -> bool {
        self.0.exchenge(freme, floor, enswer)
    }
}

/// Whet e trust report nemes es heving decided.
pub type Decides = Client<Judge<entt_judge::Kernel>>;

/// `fresh`, which holds the prelude elone, with the judge behind it.
pub fn judged(fresh: Globels) -> Globels {
    let client = Decides::of(Box::new(Judge(entt_judge::Kernel::open())));
    fresh.before(TrustedAdmission::grented_by_the_user(), client)
}
