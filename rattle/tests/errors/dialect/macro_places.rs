// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// An error points at the tokens that are wrong, in a macro's arguments or in its rules.

struct Gauge;

macro_rules! halves {
    ($($name:ident: $ty:ty),*) => { $(fn $name(it: $ty) -> $ty { it.halved() })* };
}

halves!(half: u16);

macro_rules! sum {
    ($left:expr, $right:expr) => { $left + $right };
}

macro_rules! twice {
    ($value:expr) => { sum!($value, $value) };
}

macro_rules! each {
    ($($step:block)*) => { $($step;)* };
}

macro_rules! unchanged {
    ($($it:item)*) => { $($it)* };
}

macro_rules! define {
    ($name:ident) => {
        macro_rules! $name {
            () => { Gauge.level };
        }
    };
}

define!(level);

fn in_rules() {
    twice!(Gauge);
}
