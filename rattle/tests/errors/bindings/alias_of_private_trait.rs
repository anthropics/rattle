// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

mod sealed {
    trait Secret {
        type Output;

        fn reveal(&self) {}
    }

