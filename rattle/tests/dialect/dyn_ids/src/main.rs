














        *self
        both::<&'static dyn M>(),
        both::<&'static mut dyn M>(),
        both::<Arc<dyn M>>(),
        both::<Box<dyn Any + Send>>(),
        both::<Box<dyn Any>>(),
        both::<Box<dyn Fn(&'static u8)>>(),
        both::<Box<dyn Fn() -> u8>>(),
        both::<Box<dyn Fn()>>(),
        both::<Box<dyn Fn(u8)>>(),
        both::<Box<dyn FnMut()>>(),
        both::<Box<dyn FnOnce()>>(),
        both::<Box<dyn Iterator<Item = char>>>(),
        both::<Box<dyn Iterator<Item = u32>>>(),
        both::<Box<dyn M + Send + Sync>>(),
        both::<Box<dyn M + Send>>(),
        both::<Box<dyn M + Sync>>(),
        both::<Box<dyn M>>(),
        both::<Box<dyn N>>(),
        both::<Box<dyn Of<Box<dyn M>>>>(),
        both::<Box<dyn Of<Box<dyn N>>>>(),
        both::<Box<dyn Of<u64>>>(),
        both::<Box<dyn Of<usize>>>(),
        both::<Box<dyn other::M>>(),
        both::<Box<dyn Sub>>(),
        both::<Box<dyn Two<u16, u8>>>(),
        both::<Box<dyn Two<u8, u16>>>(),
        both::<Box<dyn Wide<1>>>(),
        both::<Box<dyn Wide<2>>>(),
        both::<Rc<dyn M>>(),
        both::<Vec<Arc<dyn M>>>(),
        both::<W<Box<dyn M>>>(),
        both::<W<Box<dyn N>>>(),
    (TypeId::of::<T>(), type_name::<T>())
    // The box is a value too, and not only a way to what it holds.
    ]
    both::<Box<dyn Of<T>>>()
    both::<Box<dyn Wide<LEN>>>()
    erased.downcast_mut::<W<Box<dyn M>>>().unwrap().0 = Box::new(9u8);
    fn m(&self) -> u8 {
    fn m(&self) -> u8;
    let (ids, names): (HashSet<_>, HashSet<_>) = all().into_iter().chain(all()).unzip();
    let erased: &mut dyn Any = &mut wrapped;
    let held: Box<dyn Any> = Box::new(shared);
    let mut wrapped = W::<Box<dyn M>>(Box::new(1u8));
    let outer: &dyn Any = &held;
    let shared: Arc<dyn M> = Arc::new(7u8);
    println!("{} {} {}", all().len(), ids.len(), names.len());
    println!("{} {}", held.is::<Arc<dyn N>>(), held.is::<Arc<u8>>());
    println!("{} {}", outer.is::<Box<dyn Any>>(), outer.is::<Arc<dyn M>>());
    println!("{}", (*held).type_id() == TypeId::of::<Arc<dyn M>>());
    println!("{}", both::<Box<dyn M + Send + Sync>>() == both::<Box<dyn Sync + Send + M>>());
    println!("{}", held.downcast_ref::<Arc<dyn M>>().unwrap().m());
    println!("{}", held.type_id() == TypeId::of::<Box<dyn Any>>());
    println!("{}", of::<usize>() == both::<Box<dyn Of<usize>>>());
    println!("{}", wide::<2>() == both::<Box<dyn Wide<2>>>());
    println!("{}", wrapped.0.m());
    pub trait M {}
    vec![
    }
#[inline(never)]
#[inline(never)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A pointer to a `dyn` is `Any`. Its id and its name go by its traits, their arguments and its markers.
fn all() -> Vec<(TypeId, &'static str)> {
fn both<T: Any>() -> (TypeId, &'static str) {
fn main() {
fn of<T: Any>() -> (TypeId, &'static str) {
fn wide<const LEN: usize>() -> (TypeId, &'static str) {
impl M for u8 {
mod other {
struct W<T>(T);
trait M {
trait N {}
trait Of<T> {}
trait Sub: M {}
trait Two<A, B> {}
trait Wide<const LEN: usize> {}
use std::any::{Any, TypeId, type_name};
use std::collections::HashSet;
use std::rc::Rc;
use std::sync::Arc;
}
}
}
}
}
}
}
}
