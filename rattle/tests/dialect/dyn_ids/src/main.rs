// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A pointer to a `dyn` is `Any`. Its id and its name go by its traits, their arguments and its markers.

use std::any::{Any, TypeId, type_name};
use std::collections::HashSet;
use std::rc::Rc;
use std::sync::Arc;

trait M {
    fn m(&self) -> u8;
}
trait N {}
trait Sub: M {}
trait Of<T> {}
trait Two<A, B> {}
trait Wide<const LEN: usize> {}

mod other {
    pub trait M {}
}

struct W<T>(T);

impl M for u8 {
    fn m(&self) -> u8 {
        *self
    }
}

fn both<T: Any>() -> (TypeId, &'static str) {
    (TypeId::of::<T>(), type_name::<T>())
}

fn all() -> Vec<(TypeId, &'static str)> {
    vec![
        both::<Box<dyn M>>(),
        both::<Box<dyn N>>(),
        both::<Arc<dyn M>>(),
        both::<Rc<dyn M>>(),
        both::<&'static dyn M>(),
        both::<&'static mut dyn M>(),
        both::<Box<dyn M + Send>>(),
        both::<Box<dyn M + Sync>>(),
        both::<Box<dyn M + Send + Sync>>(),
        both::<Box<dyn Sub>>(),
        both::<Box<dyn other::M>>(),
        both::<Box<dyn Of<u64>>>(),
        both::<Box<dyn Of<usize>>>(),
        both::<Box<dyn Of<Box<dyn M>>>>(),
        both::<Box<dyn Of<Box<dyn N>>>>(),
        both::<Box<dyn Two<u8, u16>>>(),
