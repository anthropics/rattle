// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use shelf::prelude::*;

mod left {
    pub use super::right::*;

    pub const LEFT: u8 = 1;

    pub trait Same {}
}

mod right {
    pub use super::left::*;

    pub const RIGHT: u8 = 2;
}

mod other {
    pub trait Same {}
}

mod u16 {
    pub const MAX: u8 = 7;
}

use left::*;
use other::*;

trait Start {
    fn start() -> u8;
}

trait Restart {
    fn start() -> u8;
}

trait Vehicle {
    type Motor: Start;
}

struct Engine;

// Each waits for the next.
type Drive = Power;
type Power = Plant;
type Plant = Engine;

impl Engine {
