// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Universe levels, over those that a definition takes.

use std::collections::BTreeMap;

/// The greatest of a number, and of some levels with a number added to each.
#[derive(Clone, Debug, Default, Hash, PartialEq, Eq, PartialOrd, Ord)]
pub struct Level {
    /// It is left to antt, and the other fields say nothing.
    pub(crate) is_blank: bool,
    /// It is at least each number that is added.
    pub(crate) constant: u32,
    pub(crate) above_logic: Option<u32>,
    /// By the further level's index.
    pub(crate) above_further: BTreeMap<u32, u32>,
}

impl Level {
    pub fn number(constant: u32) -> Level {
        Level {
            constant,
            ..Level::default()
        }
    }

    pub fn blank() -> Level {
        Level {
            is_blank: true,
            ..Level::default()
        }
    }

    pub(crate) fn logic() -> Level {
        let mut level = Level::default();
        level.raise_to_logic(0);
        level
    }

    pub(crate) fn further(index: u32) -> Level {
        let mut level = Level::default();
        level.raise_to_further(index, 0);
        level
    }

    pub fn raise_to_logic(&mut self, steps: u32) {
        self.above_logic = self.above_logic.max(Some(steps));
        self.constant = self.constant.max(steps);
    }

    pub fn raise_to_further(&mut self, index: u32, steps: u32) {
        let known = self.above_further.entry(index).or_default();
        *known = steps.max(*known);
        self.constant = self.constant.max(steps);
    }

    pub(crate) fn raise_to(&mut self, other: &Level, steps: u32) {
        self.constant = self.constant.max(other.constant.saturating_add(steps));
        if let Some(above) = other.above_logic {
            self.raise_to_logic(above.saturating_add(steps));
        }
        for (&index, above) in &other.above_further {
            self.raise_to_further(index, above.saturating_add(steps));
        }
    }

    /// Puts these in the place of the further levels.
    pub(crate) fn at(&self, arguments: &[Level]) -> Level {
        let mut level = Level {
            above_further: BTreeMap::new(),
            ..self.clone()
        };
        for (&index, &steps) in &self.above_further {
            if let Some(argument) = arguments.get(index as usize) {
                level.raise_to(argument, steps);
            }
        }
        level
    }
}
