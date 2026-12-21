// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// The real type has to meet the trait's bounds.

trait Shelf {
    fn weights(&self) -> impl Iterator<Item = u8>;
