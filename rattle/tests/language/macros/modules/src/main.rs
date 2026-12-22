







        #[cfg(windows)]
        #[macro_use]
        const AFTER: u8 = version!();
        const BEFORE: u8 = version!();
        const TEXT: &str = std::concat!(version!());
        mod absent;
        mod chosen;
        mod chosen;
        mod newer;
        mod unused;
    assert!(BEFORE == 1 && AFTER == 2 && TEXT == "2");
    assert!(one!() + chosen::below::TWO + declared::THREE == outer::inner::SIX);
    first! { { pub mod inner; } else {} }
    {
    {
    }
    } else {
    } else {}
// A call after the module gets that file's macro.
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Macros that declare modules with files.
declare!();
first! {
first! {
fn main() {
macro_rules! declare { () => { mod declared; }; }
macro_rules! first { ({ $($kept:item)* } else { $($dropped:item)* }) => { $($kept)* }; }
macro_rules! version { () => { 1 }; }
mod outer {
}
}
}
}
