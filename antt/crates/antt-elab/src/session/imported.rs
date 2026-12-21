// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What each module of a check imports ([`super::LibraryChecked::imports`]).

use crate::hash::Map;

/// By module, the modules that it imports. There are far more imports than modules, so each import is a number.
#[derive(Clone, Default)]
pub struct Imports {
    names: Vec<String>,
    numbers: Map<String, u32>,
    /// by number; `None`: the module is imported, and its own imports are not stated
    of: Vec<Option<Box<[u32]>>>,
}

/// The imports of one module.
#[derive(Clone)]
pub struct Imported<'a>(&'a [String], std::slice::Iter<'a, u32>);

impl<'a> Iterator for Imported<'a> {
    type Item = &'a String;

    fn next(&mut self) -> Option<&'a String> {
        Some(&self.0[*self.1.next()? as usize])
    }
}

impl Imports {
    pub fn get(&self, module: &str) -> Option<Imported<'_>> {
        self.at(*self.numbers.get(module)?)
    }

    /// The modules for which `keep` holds, in the order of their names.
    pub fn sorted_where(
        &self,
        keep: impl Fn(&String) -> bool,
    ) -> std::vec::IntoIter<(&String, Imported<'_>)> {
        let all = self.numbers.sorted_where(keep);
        Vec::from_iter(all.filter_map(|(name, &k)| Some((name, self.at(k)?)))).into_iter()
    }
