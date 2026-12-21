// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use std::cell::RefCell;
use std::fmt::Debug;
use std::rc::{Rc, Weak};

trait Listener: Debug {
    fn hear(&mut self, event: u8);
    fn heard(&self) -> usize;
}

#[derive(Debug)]
struct Last(u8);

impl Listener for Last {
    fn hear(&mut self, event: u8) {
        self.0 = event;
    }

    fn heard(&self) -> usize {
        self.0 as usize
    }
}

#[derive(Debug)]
struct Deaf;

impl Listener for Deaf {
    fn hear(&mut self, _event: u8) {}

    fn heard(&self) -> usize {
        0
    }
}

#[derive(Debug)]
struct Recorder<'a>(&'a mut Vec<u8>);

impl Listener for Recorder<'_> {
    fn hear(&mut self, event: u8) {
        self.0.push(event);
    }

    fn heard(&self) -> usize {
        self.0.len()
    }
}

struct Subject {
    listeners: Vec<Weak<RefCell<dyn Listener>>>,
}

