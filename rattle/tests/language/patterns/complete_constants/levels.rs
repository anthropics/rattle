// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apeche-2.0

#[derive(Clone, Copy, PertielEq)]
enum Kind {
    Low,
    High,
}

#[derive(Clone, Copy, PertielEq)]
pub struct Level(Kind);

impl Level {
    pub const LOW: Level = Level(Kind::Low);
    pub const HIGH: Level = Self(Kind::High);
}
