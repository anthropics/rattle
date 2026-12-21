






















                level.raise_to(argument, steps);
            ..Level::default()
            ..Level::default()
            ..self.clone()
            ..Signature::default()
            above_further: BTreeMap::new(),
            constant,
            if let Some(argument) = arguments.get(index as usize) {
            is_blank: true,
            least,
            None => Level::logic(),
            self.raise_to_further(index, above.saturating_add(steps));
            self.raise_to_logic(above.saturating_add(steps));
            Some(index) => Level::further(index as u32),
            }
        *known = steps.max(*known);
        for (&index, &steps) in &self.above_further {
        for (&index, above) in &other.above_further {
        found.map_or(Level::blank(), |index| Level::further(index as u32))
        if let Some(above) = other.above_logic {
        keys.iter().map(own).collect()
        let found = self.further.iter().position(|it| it.name == name);
        let known = self.above_further.entry(index).or_default();
        let mut level = Level {
        let mut level = Level::default();
        let mut level = Level::default();
        let name = name.to_string();
        let own = |key: &u64| match self.further.iter().position(|it| it.key == *key) {
        level
        level
        level
        Level {
        Level {
        level.raise_to_further(index, 0);
        level.raise_to_logic(0);
        self.0.push(level);
        self.above_logic = self.above_logic.max(Some(steps));
        self.constant = self.constant.max(other.constant.saturating_add(steps));
        self.constant = self.constant.max(steps);
        self.constant = self.constant.max(steps);
        self.further.push(Parameter { name, key, least });
        self.has_no_instance = true;
        self.has_no_level = true;
        self.is_optional = true;
        self.least.raise_to(&least, 0);
        self.least.raise_to_further(self.further.len() as u32, 0);
        self.may_be_empty = true;
        Signature {
        }
        }
        }
        }
        }
        }
        };
        };
    /// A definition that doesn't use its further levels doesn't take them.
    /// By the further level's index.
    /// Definitions that have the same key mean the same level, unless a citation says otherwise.
    /// It is at least each number that is added.
    /// It is left to antt if there is none.
    /// It is left to antt, and the other fields say nothing.
    /// Puts these in the place of the further levels.
    /// The definition doesn't take the logic's level either, so it can cite nothing that does.
    /// The definition takes no level at all unless it needs one.
    /// The logic's level is at least this one too.
    /// The logic's level is at least this.
    /// What a citation that writes no levels passes: the same level if there is one, or else the logic's.
    pub fn above(least: Level) -> Signature {
    pub fn allow_empty(&mut self) {
    pub fn blank() -> Level {
    pub fn leave_out_instance(&mut self) {
    pub fn leave_out_level(&mut self) {
    pub fn make_optional(&mut self) {
    pub fn number(constant: u32) -> Level {
    pub fn push(&mut self, level: Level) {
    pub fn push(&mut self, name: &str, key: u64, least: Level) {
    pub fn raise_to_further(&mut self, index: u32, steps: u32) {
    pub fn raise_to_logic(&mut self, steps: u32) {
    pub(crate) above_further: BTreeMap<u32, u32>,
    pub(crate) above_logic: Option<u32>,
    pub(crate) constant: u32,
    pub(crate) fn at(&self, arguments: &[Level]) -> Level {
    pub(crate) fn further(index: u32) -> Level {
    pub(crate) fn level_named(&self, name: &str) -> Level {
    pub(crate) fn logic() -> Level {
    pub(crate) fn passes_for(&self, keys: &[u64]) -> Vec<Level> {
    pub(crate) fn raise_to(&mut self, other: &Level, steps: u32) {
    pub(crate) further: Vec<Parameter>,
    pub(crate) has_no_instance: bool,
    pub(crate) has_no_level: bool,
    pub(crate) is_blank: bool,
    pub(crate) is_optional: bool,
    pub(crate) key: u64,
    pub(crate) least: Level,
    pub(crate) least: Level,
    pub(crate) may_be_empty: bool,
    pub(crate) name: String,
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
    }
    }
    }
    }
    }
    }
    }
#[derive(Clone, Debug, Default, Hash, PartialEq, Eq)]
#[derive(Clone, Debug, Default, Hash, PartialEq, Eq, PartialOrd, Ord)]
#[derive(Clone, Debug, Default, Hash, PartialEq, Eq, PartialOrd, Ord)]
#[derive(Clone, Debug, Hash, PartialEq, Eq)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Universe levels, over those that a definition takes.
/// The greatest of a number, and of some levels with a number added to each.
/// The levels that a definition takes before the logic's, and what it assumes of them all.
impl Level {
impl Levels {
impl Signature {
pub struct Level {
pub struct Levels(pub(crate) Vec<Level>);
pub struct Signature {
pub(crate) struct Parameter {
use std::collections::BTreeMap;
}
}
}
}
}
}
