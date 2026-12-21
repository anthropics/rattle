// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Calls that take a `dyn`'s box, with borrowed arguments and results.

trait Step {
    fn pick<'a>(self: Box<Self>, log: &mut u8, text: &'a str) -> &'a str;

    fn next(self: Box<Self>, names: &mut Vec<String>) -> Box<dyn Step>;

    fn count(self: Box<Self>, names: &mut Vec<String>, count: usize);
}

impl Step for u8 {
    fn pick<'a>(self: Box<Self>, log: &mut u8, text: &'a str) -> &'a str {
        *log = *self;
        text
    }

    fn next(self: Box<Self>, names: &mut Vec<String>) -> Box<dyn Step> {
        names.push(self.to_string());
        Box::new(*self / 2)
    }

    fn count(self: Box<Self>, names: &mut Vec<String>, count: usize) {
        names.push(count.to_string());
    }
}
