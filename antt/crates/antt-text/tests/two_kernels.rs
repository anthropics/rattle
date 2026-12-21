// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use antt_terms::Globals;
use antt_terms::trust::TrustedAdmission;
use antt_text::Session;
use antt_text::door::{Door, Kernel, client::Client, two::Two};

/// A kernel with one answer for all.
struct Says(&'static [u8]);

impl Kernel for Says {
    fn connect(&self) -> Box<dyn Door> {
        Box::new(Says(self.0))
    }
}

impl Door for Says {
    fn exchange(&mut self, _: &[u8], _: usize, answer: &mut Vec<u8>) -> bool {
        answer.extend(self.0);
        true
    }
}

const YES: &[u8] = &[0, 0, 7, 0, 0];
const DIFFER: &[u8] = &[1, 0, 7, 0, 0];
const NO: &[u8] = &[2, 1, b'X', 0, 7, 0, 0];
const LIMIT: &[u8] = &[3, 2, 0, 7, 7, 0, 7, 0, 0];

/// Whether a definition is admitted and a written judgment stands, and what was seconded, if the first kernel says yes.
fn under(second: &'static [u8], compared: bool) -> ([bool; 2], Option<[u64; 2]>) {
    antt_terms::with_large_stack(move |stack| {
