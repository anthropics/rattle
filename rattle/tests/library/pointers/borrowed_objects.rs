


















                listener.borrow_mut().hear(event);
                told += 1;
            if let Some(listener) = listener.upgrade() {
            }
        0
        for listener in &self.listeners {
        let mut told = 0;
        let recorder: Rc<RefCell<dyn Listener + '_>> = Rc::new(RefCell::new(Recorder(&mut events)));
        self.0 = event;
        self.0 as usize
        self.0.len()
        self.0.push(event);
        told
        twice(&mut *recorder.borrow_mut());
        }
    borrowing();
    drop(deaf);
    drop(reader);
    fn hear(&mut self, _event: u8) {}
    fn hear(&mut self, event: u8) {
    fn hear(&mut self, event: u8) {
    fn hear(&mut self, event: u8);
    fn heard(&self) -> usize {
    fn heard(&self) -> usize {
    fn heard(&self) -> usize {
    fn heard(&self) -> usize;
    fn tell(&self, event: u8) -> usize {
    let _writer = last.borrow_mut();
    let cell = RefCell::new(Last(0));
    let deaf: Rc<RefCell<dyn Listener>> = Rc::new(RefCell::new(Deaf));
    let hidden: &RefCell<dyn Listener> = &cell;
    let last = Rc::new(RefCell::new(Last(0)));
    let mut events = Vec::new();
    let reader = shared.borrow();
    let shared: Rc<RefCell<dyn Listener>> = last.clone();
    let subject = Subject { listeners: vec![Rc::downgrade(&shared), Rc::downgrade(&deaf)] };
    listener.hear(1);
    listener.hear(2);
    listeners: Vec<Weak<RefCell<dyn Listener>>>,
    observing();
    println!("{events:?} {}", cell.into_inner().0);
    println!("{shared:?} {:?}", shared.borrow());
    println!("{shared:?} {} {}", shared.try_borrow().is_err(), shared.try_borrow_mut().is_err());
    println!("{} {} {}", reader.heard(), last.try_borrow_mut().is_err(), shared.try_borrow().is_ok());
    println!("{} {}", subject.tell(7), last.borrow().0);
    println!("{} {}", subject.tell(8), shared.borrow().heard());
    twice(&mut *hidden.borrow_mut());
    {
    }
    }
    }
    }
    }
    }
    }
#[derive(Debug)]
#[derive(Debug)]
#[derive(Debug)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
fn borrowing() {
fn main() {
fn observing() {
fn twice(listener: &mut dyn Listener) {
impl Listener for Deaf {
impl Listener for Last {
impl Listener for Recorder<'_> {
impl Subject {
struct Deaf;
struct Last(u8);
struct Recorder<'a>(&'a mut Vec<u8>);
struct Subject {
trait Listener: Debug {
use std::cell::RefCell;
use std::fmt::Debug;
use std::rc::{Rc, Weak};
}
}
}
}
}
}
}
}
}
}
