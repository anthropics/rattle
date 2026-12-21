








    #![cfg(windows)]
    after();
    assert!(value!() == kept::inner::ONE);
    macro_rules! value { () => { 2 }; }
    pub mod inner;
    pub mod inner;
#[macro_use]
#[path = "missing"]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A module that leaves itself out takes its outer attributes with it.
fn main() {
macro_rules! open { ($module:item) => { #[macro_use] $module fn after() {} }; }
macro_rules! value { () => { 1 }; }
mod gone {
mod kept {
open!(mod also_gone { #![cfg(windows)] });
}
}
}
