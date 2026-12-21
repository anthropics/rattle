// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An associated type's own associated types can be dropped too.

use std::ops::{Add, Range};
use std::rc::Rc;

trait Source {
    type Iter: Iterator;

    fn open(&self) -> Self::Iter;
}

struct Copies(Rc<u8>);

impl Source for Copies {
    type Iter = std::vec::IntoIter<Rc<u8>>;

    fn open(&self) -> Self::Iter {
        vec![self.0.clone(), self.0.clone()].into_iter()
    }
}

impl Source for Range<u8> {
    type Iter = Range<u8>;

    fn open(&self) -> Range<u8> {
        self.clone()
    }
}

fn skip_all<S: Source>(source: &S) {
    for _item in source.open() {}
}
