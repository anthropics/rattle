// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Lets several threads build one module's definitions.

use std::sync::Mutex;
use std::sync::PoisonError;

use crate::module::Module;

/// A thread defines items in a part of its own, where it counts location ids from 0. A part is plain data
/// until a check, so nothing ties it to that thread.
pub struct Parts {
    empty: Module,
    /// How many definitions they have in all.
    total: usize,
    /// Each with its position, and how many location ids it has.
    finished: Mutex<Vec<(usize, Module, u32)>>,
}

/// The host shares it between threads.
const _: fn() = || {
    fn is_shareable<T: Send + Sync>() {}
    is_shareable::<Parts>();
};

impl Parts {
    pub fn of(module: &Module, total: usize) -> Parts {
        Parts {
            empty: module.new_part(),
            total,
            finished: Mutex::default(),
        }
