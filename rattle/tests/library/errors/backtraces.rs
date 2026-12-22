


    assert_eq!(Backtrace::force_capture().status(), BacktraceStatus::Unsupported);
    assert_eq!(failure.0.status(), BacktraceStatus::Disabled);
    assert_eq!(format!("{failure:?}: {}", failure.0), "Failure(<disabled>): disabled backtrace");
    let failure = Failure(Backtrace::capture());
#[derive(Debug)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
fn main() {
struct Failure(Backtrace);
use std::backtrace::{Backtrace, BacktraceStatus};
}
