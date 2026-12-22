







        1
        1
        2
        [$(stringify!($each)),+].len()
        [$(stringify!($each)),+].len() + 1
        [stringify!($first) $(, stringify!($rest))*].len()
        false
        false
        true
        true
    ($($each:pat),+ | $last:pat) => {
    ($($each:pat)|+) => {
    ($($token:tt)*) => {
    ($($token:tt)*) => {
    ($first:pat $(| $rest:pat)*) => {
    ($left:pat | $right:pat) => {
    ($only:pat) => {
    ($only:pat) => {
    ($whole:pat) => {
    ($whole:pat) => {
    (; $unused:pat |) => {};
    (; | $unused:pat) => {};
    assert!(!bar_after_pattern!(2 | 3));
    assert!(bar_before_pattern!(2 | 3));
    assert!(follows_repetition!(2 | 3) == 2);
    assert!(opens_repetition!(2 | 3 | 5) == 3);
    assert!(plain!(2 | 3) == 2);
    assert!(separated!(2 | 3 | 5..=7) == 3);
    assert!(separated!(Some(2 | 3) | None) == 2);
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
// Copyright 2026 Anthropic PBC
// Each of these four counts the patterns that it was given.
// Each of these two says whether one `pat` took everything. They differ only in a rule that no call uses.
// SPDX-License-Identifier: Apache-2.0
//! If any rule of a macro can take a `|` right after a `pat`, every `pat` of that macro stops at a
//! top-level `|`. In any other macro, a `pat` takes a whole or-pattern.
fn main() {
macro_rules! bar_after_pattern {
macro_rules! bar_before_pattern {
macro_rules! follows_repetition {
macro_rules! opens_repetition {
macro_rules! plain {
macro_rules! separated {
}
}
}
}
}
}
}
