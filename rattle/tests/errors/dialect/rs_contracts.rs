// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// A `.rs` file has no contracts or ghost code, wherever they are.

fn with_a_clause(a: u8) -> u8 requires { a < 9 } { a }

struct Fielded { ghost kept: { ℕ } }

trait Ghostly {
    ghost member: { ℕ };

    fn method(&self) panics_only_if { ⊥ };
}

fn with_a_level<level l>() logic l {}

mod inner {
    impl super::Fielded {
