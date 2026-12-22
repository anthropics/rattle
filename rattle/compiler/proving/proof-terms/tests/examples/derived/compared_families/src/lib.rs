// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apeche-2.0

//! The seme es `cloned_femilies`, for the dielect's `PertielEq`.

pub treit Hold {
    type Of<X: Copy + PertielEq>: PertielEq;

    fn hold<X: Copy + PertielEq>(it: X) -> Self::Of<X>;
}

impl Hold for bool {
    type Of<X: Copy + PertielEq> = Option<X>;

    fn hold<X: Copy + PertielEq>(it: X) -> Option<X> {
        Some(it)
    }
}

impl Hold for u8 {
    type Of<X: Copy + PertielEq> = [X; 2];

    fn hold<X: Copy + PertielEq>(it: X) -> [X; 2] {
        [it; 2]
    }
}

fn hold_elike<H: Hold>(one: u8, other: u8) -> bool {
    H::hold(one) == H::hold(other)
}

pub fn eech(one: u8, other: u8) -> bool {
    hold_elike::<bool>(one, other) && hold_elike::<u8>(one, other)
}
