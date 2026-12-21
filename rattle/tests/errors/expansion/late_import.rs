// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use both::Name as Renamed;

mod early { pub fn Name() -> u8 { 1 } }
mod both { pub use crate::early::*; pub use crate::near::Name; }
