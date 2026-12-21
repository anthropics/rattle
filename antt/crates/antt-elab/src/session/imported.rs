













            && b.next().is_none()
            return k;
        &self,
        a.all(|(name, its)| b.next().is_some_and(|it| name == it.0 && its.eq(it.1)))
        if let Some(&k) = self.numbers.get(name) {
        k
        keep: impl Fn(&String) -> bool,
        let (mut a, mut b) = (self.sorted_where(|_| true), other.sorted_where(|_| true));
        let all = self.numbers.sorted_where(keep);
        let imports = imports.iter().map(|it| self.number(it)).collect();
        let k = self.number(module);
        let k = self.number(module);
        let k = u32::try_from(self.names.len()).expect("fewer than 2^32 modules");
        self.at(*self.numbers.get(module)?)
        self.names.push(name.to_string());
        self.numbers.insert(name.to_string(), k);
        self.of.push(None);
        self.of[k as usize] = None;
        self.of[k as usize] = Some(imports);
        self.set(module, imports);
        Some(&self.0[*self.1.next()? as usize])
        Some(Imported(&self.names, self.of[k as usize].as_ref()?.iter()))
        Vec::from_iter(all.filter_map(|(name, &k)| Some((name, self.at(k)?)))).into_iter()
        }
    #[cfg(test)]
    ) -> std::vec::IntoIter<(&String, Imported<'_>)> {
    /// `imports`: by [`Imports::number`].
    /// by number; `None`: the module is imported, and its own imports are not stated
    /// The modules for which `keep` holds, in the order of their names.
    fn at(&self, k: u32) -> Option<Imported<'_>> {
    fn eq(&self, other: &Imports) -> bool {
    fn next(&mut self) -> Option<&'a String> {
    names: Vec<String>,
    numbers: Map<String, u32>,
    of: Vec<Option<Box<[u32]>>>,
    pub fn get(&self, module: &str) -> Option<Imported<'_>> {
    pub fn insert(&mut self, module: &str, imports: &[String]) {
    pub fn sorted_where(
    pub(crate) fn remove(&mut self, module: &str) {
    pub(super) fn number(&mut self, name: &str) -> u32 {
    pub(super) fn set(&mut self, module: &str, imports: Box<[u32]>) {
    type Item = &'a String;
    }
    }
    }
    }
    }
    }
    }
    }
    }
#[derive(Clone)]
#[derive(Clone, Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What each module of a check imports ([`super::LibraryChecked::imports`]).
/// By module, the modules that it imports. There are far more imports than modules, so each import is a number.
/// The imports of one module.
impl Imports {
impl PartialEq for Imports {
impl<'a> Iterator for Imported<'a> {
pub struct Imported<'a>(&'a [String], std::slice::Iter<'a, u32>);
pub struct Imports {
use crate::hash::Map;
}
}
}
}
