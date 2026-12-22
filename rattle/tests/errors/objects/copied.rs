






        unreachable!()
    fn clone(&self) -> Self {
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Two copies could both change what they point to.
fn main() {}
impl Clone for &mut (dyn Own + 'static) {
impl Copy for &mut (dyn Own + 'static) {}
impl Copy for Pin<&mut (dyn Own + 'static)> {}
trait Own {}
use std::pin::Pin;
}
