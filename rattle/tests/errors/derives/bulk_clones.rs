// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

struct Cloned;

impl Clone for Cloned {
    fn clone(&self) -> Cloned {
        Cloned
    }

    fn clone_in_bulk() {}
}

struct Filled;

impl Clone for Filled {
    fn clone(&self) -> Filled {
        Filled
    }

    fn fill_in_bulk() {}
}
