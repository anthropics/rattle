// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! If any rule of a macro can take a `|` right after a `pat`, every `pat` of that macro stops at a
//! top-level `|`. In any other macro, a `pat` takes a whole or-pattern.

// Each of these four counts the patterns that it was given.
macro_rules! separated {
    ($($each:pat)|+) => {
        [$(stringify!($each)),+].len()
    };
}

macro_rules! plain {
    ($only:pat) => {
        1
    };
    ($left:pat | $right:pat) => {
        2
    };
}

macro_rules! opens_repetition {
    ($first:pat $(| $rest:pat)*) => {
        [stringify!($first) $(, stringify!($rest))*].len()
    };
}

macro_rules! follows_repetition {
    ($only:pat) => {
        1
    };
    ($($each:pat),+ | $last:pat) => {
        [$(stringify!($each)),+].len() + 1
