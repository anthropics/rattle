// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// If a `dyn` lists one call trait twice, a pointer to it isn't a closure with the second signature.
// With `'static` in both places, the borrow checker couldn't tell the two apart.

trait Twice: Fn(&'static u64) -> u8 + Fn(&u8) -> [u64; 8] {}

