// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Counting a text's parts and what a collection gives away, and pairing from the back.

use std::collections::{LinkedList, VecDeque};

struct Loud(u8);

impl Drop for Loud {
    fn drop(&mut self) {
        println!("drop {}", self.0);
    }
}

/// It says when it steps.
struct Telling(u8);

impl Iterator for Telling {
    type Item = u8;

    fn next(&mut self) -> Option<u8> {
        None
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        (self.0 as usize, Some(self.0 as usize))
    }
}

impl DoubleEndedIterator for Telling {
    fn next_back(&mut self) -> Option<u8> {
        println!("next_back at {}", self.0);
        self.0 = self.0.checked_sub(1)?;
        Some(self.0)
    }
}

impl ExactSizeIterator for Telling {}

fn texts() {
    for text in ["", ",", "a", "a,", ",a, b,,c\td ", "é,日本,"] {
        let splits = [
            text.split(',').count(),
            text.rsplit(',').count(),
            text.splitn(2, ',').count(),
            text.rsplitn(3, ',').count(),
