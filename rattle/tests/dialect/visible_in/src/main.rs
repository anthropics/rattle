// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `pub(in path)` names any module around the item.

mod outer {
    pub mod inner {
        pub struct Made {
            pub(in crate::outer) number: u8,
        }

        impl Made {
            pub(in crate::outer) fn new() -> Made {
                Made { number: own() }
            }
        }

