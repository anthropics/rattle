// Modified by Anthropic, 2026-12-14
// See NOTICE for its origin and license.

//! Methods of a `dyn` itself.

use std::any::Any;
use std::pin::Pin;
use std::rc::Rc;
use std::sync::Arc;

trait Counter {
    fn get(&self) -> u32;
    fn add(&mut self, amount: u32);
}

struct Plain(u32);

impl Counter for Plain {
    fn get(&self) -> u32 {
        self.0
    }

    fn add(&mut self, amount: u32) {
        self.0 += amount;
    }
}

impl dyn Counter {
    const STEP: u32 = 2;

    fn doubled(&self) -> u32 {
        self.get() * 2
    }

    fn step(&mut self) -> &mut Self {
        self.add(Self::STEP);
        self
    }

    fn larger<'a>(&'a self, other: &'a Self) -> &'a Self {
        if other.get() > Self::get(self) { other } else { self }
    }

    fn boxed(start: u32) -> Box<Self> {
        Box::new(Plain(start))
    }

    fn into_count(self: Box<Self>) -> u32 {
        self.get()
    }

    fn owners(self: &Rc<Self>) -> usize {
        Rc::strong_count(self)
    }

    fn shared_count(self: Arc<Self>) -> u32 {
        self.get()
    }

    fn pinned_count(self: Pin<&mut Self>) -> u32 {
        self.get()
    }

    fn name(&self) -> &'static str {
        "plain dyn"
    }
}

trait Reads {
    fn read(&self) -> u8;
}

impl Reads for Plain {
    fn read(&self) -> u8 {
        1
    }
}

impl dyn Reads {
    fn read(&mut self) -> u8 {
        2
    }
}

impl dyn Counter + Send {
    fn name(&self) -> &'static str {
        "dyn and Send"
    }
}

trait Named {
    fn name(&self) -> &'static str;
}

impl Named for &(dyn Counter + Sync) {
    fn name(&self) -> &'static str {
        "trait for Sync"
    }
}

impl Named for &(dyn Counter + 'static) {
    fn name(&self) -> &'static str {
        "trait"
    }
}

trait Wider: Counter {}

impl Wider for Plain {}

impl Named for &dyn Wider {
    fn name(&self) -> &'static str {
        "trait for the subtrait"
    }
}

trait Views {
    fn view(&self) -> &str;
}

struct Lent<'a>(&'a str);

impl Views for Lent<'_> {
