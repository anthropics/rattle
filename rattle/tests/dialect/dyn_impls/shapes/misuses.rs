// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

trait A {
    fn f(&self) -> u8;
}

trait Wider: A {}

impl dyn A {
    fn f(&self) -> u8 {
        1
    }

    fn shared(&self) {}

    fn unique(&mut self) {}
}

fn clashes(it: &(dyn A + 'static)) -> u8 {
    it.f()
