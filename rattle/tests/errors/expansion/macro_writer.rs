// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

mod hidden {
    macro_rules! writer {
        () => { fn inner() -> u8 { 1 } };
    }
    pub(crate) use writer as renamed;
}
