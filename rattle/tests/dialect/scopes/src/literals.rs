// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

macro_rules! labeled {
    ($name:ident) => { concat!(stringify!($name), " is {}") };
}

macro_rules! here {
    () => { line!() };
}

fn whereabouts() {
    assert!(line!() == 13);
    assert!(
