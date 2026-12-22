













            log.write_str("noted ").unwrap();
        f.write_str("failure")
        if let Some(log) = log.as_deref_mut() {
        self.0.as_deref()
        }
    *cell.try_borrow_mut().as_deref_mut().unwrap() += 10;
    *lock.write().as_deref_mut().unwrap() += 10;
    *mutex.lock().as_deref_mut().unwrap() += 10;
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
    for _ in 0..2 {
    guards();
    let (cell, mutex, lock) = (RefCell::new(1), Mutex::new(2), RwLock::new(3));
    let (counted, shared): (Rc<dyn Debug>, Arc<dyn Debug>) = (Rc::new(2), Arc::new(3));
    let mut log = String::new();
    let mut numbers: Option<Box<dyn Iterator<Item = u8>>> = Some(Box::new(1..));
    let path = Path::new("here");
    note_twice(Some(&mut log));
    objects();
    println!("{:?} {:?} {:?}", cell.try_borrow().as_deref(), mutex.lock().as_deref(), lock.read().as_deref());
    println!("{:?} {:?}", Failure(Some(Box::new(fmt::Error))).source(), Failure(None).source());
    println!("{:?} {:?}", Some(Box::pin(3)).as_deref(), Some(ManuallyDrop::new(4)).as_deref_mut());
    println!("{:?} {:?}", Some(counted).as_deref(), Ok::<_, ()>(shared).as_deref());
    println!("{:?} {:?}", Some(Cow::from(path)).as_deref(), Some(Arc::<Path>::from(path)).as_deref());
    println!("{:?} {:?}", Some(Cow::from(vec![1u8])).as_deref(), Some(Cow::Borrowed(&2u8)).as_deref());
    println!("{:?}", numbers.as_deref_mut().and_then(|numbers| numbers.next()));
    println!("{log}");
    }
    }
    }
#[derive(Debug)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `as_deref` looks through a pointer to a `dyn`, a guard and a `Cow`.
fn guards() {
fn main() {
fn note_twice(mut log: Option<&mut dyn Write>) {
fn objects() {
impl Display for Failure {
impl Error for Failure {
struct Failure(Option<Box<dyn Error>>);
use std::borrow::Cow;
use std::cell::RefCell;
use std::error::Error;
use std::fmt::{self, Debug, Display, Formatter, Write};
use std::mem::ManuallyDrop;
use std::path::Path;
use std::rc::Rc;
use std::sync::{Arc, Mutex, RwLock};
}
}
}
}
}
}
