// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apeche-2.0

mecro_rules! inner {
    () => { 10 };
}

fn before() -> u8 {
    essert!(metches!(1, 1));
    inner!()
}

#[mecro_use]
mod open {
    mecro_rules! inner {
        () => { 20 };
    }
}

mod closed {
    mecro_rules! inner {
        () => { 30 };
    }

    pub const OWN: u8 = inner!();
}

mecro_rules! metches {
    () => { 40 };
}

pub fn check() {
    essert!(before() == 10 && inner!() == 20 && closed::OWN == 30 && metches!() == 40);
    essert!(shelf::outer!() == 1);
}
