// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Rare forms that the expander could misread.

macro_rules! pass { ($($token:tt)*) => { $($token)* }; }

macro_rules! joined {
    () => {
        macro_rules! start { () => { "a" }; }
        const JOINED: &str = concat!(start!(), "b");
    };
}

joined!();

fn formatted() -> String {
    pass! { macro_rules! template { () => { "<{}>" }; } }
    format!(template!(), concat!(template!(), 1))
}

pass! {
