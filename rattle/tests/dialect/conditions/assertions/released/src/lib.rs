





        calls
        debug_assert!({ calls += 1; true });
        let mut calls = 0;
    "debug"
    "release"
    () => {{
    calls
    counted!()
    debug_assert!({ calls += 1; false });
    debug_assert_eq!({ calls += 10; 1 }, 2, "a message with {}", calls);
    debug_assert_ne!({ calls += 100; 1 }, 1);
    let mut calls = 0;
    }};
#[cfg(debug_assertions)]
#[cfg(not(debug_assertions))]
#[macro_export]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
macro_rules! counted {
pub const ARE_ON: bool = cfg!(debug_assertions);
pub fn count() -> u32 {
pub fn counted_there() -> u32 {
pub fn mode() -> &'static str {
pub fn mode() -> &'static str {
}
}
}
}
}
