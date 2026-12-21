// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! How the cost of a text grows with its size, for tests that guard a cliff.

use crate::session::{CheckOptions, Status, check_file_with};
use std::time::Duration;

/// Of one declaration: the steps and the peak bytes of its elaboration and of the kernel's check; and the processor time of the whole text.
#[derive(Debug)]
pub(crate) struct Cost {
    pub(crate) steps: [u64; 2],
    pub(crate) bytes: [u64; 2],
    pub(crate) time: Duration,
}

/// What the last declaration of `text` costs, which must end as `want` with no limit met. Holes are allowed.
pub(crate) fn cost(text: String, want: Status) -> Cost {
    antt_terms::with_large_stack(move |stack| {
        let run = || {
            let options = CheckOptions {
                allow_holes: true,
                for_a_report: true,
                ..CheckOptions::on(stack)
            };
            let watch = super::OnCpu::start();
            let c = check_file_with(&text, options);
            (watch.elapsed(), c)
        };
        let ((one, _), (two, c)) = (run(), run());
        let d = c.decls.last().expect("a declaration");
        let first = d.errors.first();
        assert_eq!(d.status, want, "{}: {:?}", d.name, first.map(|e| e.words()));
