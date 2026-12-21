// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A macro call that is a whole `$s:stmt` writes statements.

macro_rules! five {
    () => { 5; };
}

macro_rules! six {
    () => { 6 };
}

macro_rules! add_twice {
    ($total:ident) => { $total += 1; $total += 2; };
}

macro_rules! bind {
    ($name:ident) => { let $name = 9; };
}

