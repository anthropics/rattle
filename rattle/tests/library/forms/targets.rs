// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `as_deref` looks through a pointer to a `dyn`, a guard and a `Cow`.

use std::borrow::Cow;
use std::cell::RefCell;
use std::error::Error;
use std::fmt::{self, Debug, Display, Formatter, Write};
use std::mem::ManuallyDrop;
use std::path::Path;
use std::rc::Rc;
use std::sync::{Arc, Mutex, RwLock};

#[derive(Debug)]
struct Failure(Option<Box<dyn Error>>);

impl Display for Failure {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        f.write_str("failure")
    }
}

impl Error for Failure {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        self.0.as_deref()
    }
}

fn note_twice(mut log: Option<&mut dyn Write>) {
    for _ in 0..2 {
        if let Some(log) = log.as_deref_mut() {
            log.write_str("noted ").unwrap();
        }
    }
