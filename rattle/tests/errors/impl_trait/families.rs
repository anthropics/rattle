// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A returned type's generic associated types are as unknown as a parameter's.

use std::rc::Rc;

trait Give {
    type Of<T>;

    fn give<T>(self, it: T) -> Self::Of<T>;
}

impl<'a> Give for &'a u8 {
    type Of<T> = (&'a u8, Rc<T>);

    fn give<T>(self, it: T) -> Self::Of<T> {
        (self, Rc::new(it))
    }
}

fn giver(from: &u8) -> impl Give {
    from
}

async fn later(from: &u8) -> impl Sized {
    giver(from).give(1u8)
