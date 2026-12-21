









            added += part.definitions.len();
            empty: module.new_part(),
            finished: Mutex::default(),
            first += count;
            module.add_part(part, first);
            module.has_wrong_parts |= position != added;
            total,
        finished.push((position, part, location_count));
        finished.sort_by_key(|(position, ..)| *position);
        for (position, part, count) in finished {
        let (mut first, mut added) = (first_location_id, 0);
        let finished = self.finished.into_inner();
        let finished = self.finished.lock();
        let mut finished = finished.unwrap_or_else(PoisonError::into_inner);
        let mut finished = finished.unwrap_or_else(PoisonError::into_inner);
        module.has_wrong_parts |= added != self.total;
        part.sum_terms();
        Parts {
        self.empty.new_part()
        }
        }
    /// `first_location_id` on. If the parts overlap or one is missing, a check refuses the module.
    /// Adds their definitions in order. Each part's location ids come after those of the one before, from
    /// Each with its position, and how many location ids it has.
    /// How many definitions they have in all.
    /// Its position is how many definitions the parts before it have.
    /// Only its definitions count.
    empty: Module,
    finished: Mutex<Vec<(usize, Module, u32)>>,
    fn is_shareable<T: Send + Sync>() {}
    is_shareable::<Parts>();
    pub fn add_to(self, module: &mut Module, first_location_id: u32) {
    pub fn begin(&self) -> Module {
    pub fn finish(&self, position: usize, part: Module, location_count: u32) {
    pub fn of(module: &Module, total: usize) -> Parts {
    total: usize,
    }
    }
    }
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Lets several threads build one module's definitions.
/// A thread defines items in a part of its own, where it counts location ids from 0. A part is plain data
/// The host shares it between threads.
/// until a check, so nothing ties it to that thread.
const _: fn() = || {
impl Parts {
pub struct Parts {
use crate::module::Module;
use std::sync::Mutex;
use std::sync::PoisonError;
}
}
};
