






        Box::new(Judge(self.0.connect()))
        self.0.exchange(frame, floor, answer)
    fn connect(&self) -> Box<dyn Door> {
    fn exchange(&mut self, frame: &[u8], floor: usize, answer: &mut Vec<u8>) -> bool {
    fresh.before(TrustedAdmission::granted_by_the_user(), client)
    let client = Decides::of(Box::new(Judge(antt_judge::Kernel::open())));
    }
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! antt-judge behind a session, for the tests that admit checked items.
/// `fresh`, which holds the prelude alone, with the judge behind it.
/// What a trust report names as having decided.
impl Door for Judge<antt_judge::Door> {
impl Kernel for Judge<antt_judge::Kernel> {
pub fn judged(fresh: Globals) -> Globals {
pub struct Judge<T>(T);
pub type Decides = Client<Judge<antt_judge::Kernel>>;
use antt_terms::Globals;
use antt_terms::trust::TrustedAdmission;
use super::door::{Door, Kernel, client::Client};
}
}
}
