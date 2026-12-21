


    Renamed();
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
fn main() {
mod between { pub use crate::far::*; }
mod both { pub use crate::early::*; pub use crate::near::Name; }
mod early { pub fn Name() -> u8 { 1 } }
mod far { pub fn Name() -> u8 { 2 } }
mod near { pub struct Name {} pub use crate::between::*; }
use both::Name as Renamed;
}
