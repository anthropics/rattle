// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! antt-judge behind a session, for the tests that admit checked items.

use super::door::{Door, Kernel, client::Client};
use antt_terms::Globals;
use antt_terms::trust::TrustedAdmission;

pub struct Judge<T>(T);

impl Kernel for Judge<antt_judge::Kernel> {
    fn connect(&self) -> Box<dyn Door> {
        Box::new(Judge(self.0.connect()))
    }
}
