// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use std::backtrace::{Backtrace, BacktraceStatus};

#[derive(Debug)]
struct Failure(Backtrace);
