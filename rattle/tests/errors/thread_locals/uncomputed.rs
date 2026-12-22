


    1
    static CALLS: Cell<u8> = const { Cell::new(at_run_time()) };
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
fn at_run_time() -> u8 {
thread_local! {
use std::cell::Cell;
}
}
