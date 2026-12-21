// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A trait's impl can't be for a bare `dyn`, or give the trait a slice as its argument.

trait Plant {
    fn thirst(&self) -> u32;
}

trait Watered {
    fn cups_per_week(&self) -> u32;
}

impl Watered for dyn Plant {
    fn cups_per_week(&self) -> u32 {
        self.thirst() * 7
    }
}
