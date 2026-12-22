









        *self.borrow()
        *self.borrow_mut() = it;
        self.0.read().unwrap_or_else(PoisonError::into_inner)
        self.0.write().unwrap_or_else(PoisonError::into_inner)
        std::mem::replace(&mut self.borrow_mut(), it)
        std::mem::take(&mut self.borrow_mut())
        T: Copy,
        T: Default,
    pub fn borrow(&self) -> RwLockReadGuard<'_, T> {
    pub fn borrow_mut(&self) -> RwLockWriteGuard<'_, T> {
    pub fn get(&self) -> T
    pub fn replace(&self, it: T) -> T {
    pub fn set(&self, it: T) {
    pub fn take(&self) -> T
    where
    where
    {
    {
    }
    }
    }
    }
    }
    }
#[derive(Debug, Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `Cell` and `RefCell` for what a test's plug-in remembers: a plug-in may be called from several threads.
impl<T> RefCell<T> {
pub struct RefCell<T>(RwLock<T>);
pub type Cell<T> = RefCell<T>;
use std::sync::{PoisonError, RwLock, RwLockReadGuard, RwLockWriteGuard};
}
