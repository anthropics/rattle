






                Made { number: own() }
            1
            2
            pub(in crate::outer) fn new() -> Made {
            pub(in crate::outer) number: u8,
            }
        impl Made {
        inner::Made::new().number
        pub struct Made {
        pub(in crate::outer::inner) fn own() -> u8 {
        pub(in super::super) fn everywhere() -> u8 {
        }
        }
        }
        }
    assert!(outer::number() == 1 && outer::inner::everywhere() == 2);
    pub fn number() -> u8 {
    pub mod inner {
    }
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `pub(in path)` names any module around the item.
fn main() {
mod outer {
}
}
