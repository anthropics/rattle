






    let _ = (Value {}, Macro);
    macro_rules! four { () => { 4 }; }
    println!("{} {}", Value(), Macro!());
    pub fn Value() -> u8 { 7 }
    pub struct Macro;
    pub struct Value {}
    pub use crate::between::*;
    pub use crate::far::*;
    pub(crate) use crate::near::{Macro, Value};
    pub(crate) use four as Macro;
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! An imported name gains a meaning in another namespace late, through a chain of globs.
fn main() {
mod again {
mod between {
mod far {
mod near {
use again::{Macro, Value};
}
}
}
}
}
