





































                $table.insert($key, Clone::clone(&it));
                it
                let it = $make;
                None => _ = self.0.remove(&k),
                Some(old) => _ = self.0.insert(k, old),
            fn back(&mut self, _from: &mut &[u64]) { $(self.$field.back(_from);)* }
            fn mark(&self, _to: &mut $crate::grind::trail::Marks) { $(self.$field.mark(_to);)* }
            match old {
            None => {
            self.0 = first;
            self.0.get_mut(&k).and_then(Vec::pop);
            self.0.remove(&k);
            self.0.resize(k as usize + 1, T::default());
            self.0[k as usize] = old;
            self.1.push(k);
            Some(known) => Clone::clone(known),
            }
            }
        #[derive(Default)]
        $(#[$doc])*
        $name { $($given)* $($field: Default::default(),)* }
        &self.0
        &self.0
        &self.1
        (self.1).push((k, std::mem::replace(&mut self.0[k as usize], to)));
        for (k, old) in self.1.drain(next(from) as usize..).rev() {
        for (k, old) in self.1.drain(next(from) as usize..).rev() {
        for k in self.1.drain(next(from) as usize..) {
        for k in self.1.drain(next(from) as usize..) {
        if let Some(first) = self.1.drain(next(from) as usize..).next() {
        if new {
        if self.0.len() <= k as usize {
        impl $crate::grind::trail::Undo for $name {
        let new = self.0.insert(k.clone());
        let old = self.0.insert(k.clone(), v);
        Lists(Map::default(), Vec::new())
        match $table.get(&$key) {
        new
        Once(Set::default(), Vec::new())
        pub struct $name { $($(#[$of])* $vis $field: $ty,)* }
        self.0 = next(from) != 0;
        self.0 = next(from);
        self.0 as usize
        self.0.clone()
        self.0.contains(k)
        self.0.entry(k.clone()).or_default().push(it);
        self.0.get(k as usize).copied().unwrap_or_default()
        self.0.get(k)
        self.0.get(k).map_or(&[], |it| it)
        self.0.push(it);
        self.0.truncate(next(from) as usize);
        self.1.len()
        self.1.push((k, old));
        self.1.push(k);
        self.1.push(std::mem::replace(&mut self.0, to));
        self.iter().for_each(|it| it.mark(to));
        self.iter_mut().for_each(|it| it.back(from));
        Stack(Vec::new())
        Table(Map::default(), Vec::new())
        to.push(self.0);
        to.push(self.0.into());
        to.push(self.0.len() as u64);
        to.push(self.1.len() as u64);
        to.push(self.1.len() as u64);
        to.push(self.1.len() as u64);
        to.push(self.1.len() as u64);
        to.push(self.1.len() as u64);
        }
        }
        }
        }
        }
        }
        }
        }
        }
    ($(#[$doc:meta])* pub struct $name:ident { $($(#[$of:meta])* $vis:vis $field:ident: $ty:ty,)* }) => {
    ($name:ident { $($given:tt)* } $($field:ident)*) => {
    ($table:expr, $key:expr, $make:expr) => {
    *first
    *from = rest;
    /// A copy, for a loop under which the list may grow.
    /// Goes back to its marks, which it takes from the front.
    /// How many changes lead to it.
    /// In the order in which they came.
    /// Whether it is new.
    fn back(&mut self, from: &mut &[u64]) {
    fn back(&mut self, from: &mut &[u64]) {
    fn back(&mut self, from: &mut &[u64]) {
    fn back(&mut self, from: &mut &[u64]) {
    fn back(&mut self, from: &mut &[u64]) {
    fn back(&mut self, from: &mut &[u64]) {
    fn back(&mut self, from: &mut &[u64]) {
    fn back(&mut self, from: &mut &[u64]) {
    fn back(&mut self, from: &mut &[u64]) {
    fn back(&mut self, from: &mut &[u64]);
    fn default() -> Self {
    fn default() -> Self {
    fn default() -> Self {
    fn default() -> Self {
    fn deref(&self) -> &[T] {
    fn mark(&self, to: &mut Marks) {
    fn mark(&self, to: &mut Marks) {
    fn mark(&self, to: &mut Marks) {
    fn mark(&self, to: &mut Marks) {
    fn mark(&self, to: &mut Marks) {
    fn mark(&self, to: &mut Marks) {
    fn mark(&self, to: &mut Marks) {
    fn mark(&self, to: &mut Marks) {
    fn mark(&self, to: &mut Marks) {
    fn mark(&self, to: &mut Marks);
    let (first, rest) = from.split_first().expect("a mark");
    pub fn all(&self) -> &[K] {
    pub fn at(self) -> usize {
    pub fn changes(&self) -> usize {
    pub fn contains(&self, k: &K) -> bool {
    pub fn get(&self) -> &T {
    pub fn get(&self, k: &K) -> &[T] {
    pub fn get(&self, k: &K) -> Option<&V> {
    pub fn get(&self, k: u32) -> T {
    pub fn insert(&mut self, k: K) -> bool {
    pub fn insert(&mut self, k: K, v: V) {
    pub fn push(&mut self, it: T) {
    pub fn push(&mut self, k: K, it: T) {
    pub fn set(&mut self, k: u32, to: T) {
    pub fn set(&mut self, to: T) {
    pub fn so_far(&self) -> Vec<T> {
    type Target = [T];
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
    }
    }
    }
    }
    };
    };
    };
#[derive(Default)]
#[derive(Default)]
#[derive(Default, Clone, Copy)]
#[derive(Default, Clone, Copy)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! Containers for what a case changes, so that leaving the case costs no more than it added.
//! Each change is noted as it is made, so work may be broken off anywhere and still be undone.
/// A list that only grows, for each key.
/// A list that only grows.
/// A number: a count, or how far a list has been gone through.
/// A set that only grows.
/// A value for each number from 0 up; the default until it is set.
/// Declares a struct whose fields are all undone.
/// One value of any type, with those that it has replaced.
/// The struct with the given fields, and the default for those that are named after the braces.
/// What the table has for the key; else what the block gives, which the table keeps.
/// Where each part of the state stood.
fn next(from: &mut &[u64]) -> u64 {
impl Number {
impl Undo for Flag {
impl Undo for Number {
impl<K, T> Default for Lists<K, T> {
impl<K, V> Default for Table<K, V> {
impl<K: Eq + Hash + Clone, T> Lists<K, T> {
impl<K: Eq + Hash + Clone, V> Table<K, V> {
impl<K: Eq + Hash + Clone> Once<K> {
impl<K: Eq + Hash, T> Undo for Lists<K, T> {
impl<K: Eq + Hash, V> Undo for Table<K, V> {
impl<K: Eq + Hash> Undo for Once<K> {
impl<K> Default for Once<K> {
impl<T: Clone> Stack<T> {
impl<T: Copy + Default> Row<T> {
impl<T: Undo, const N: usize> Undo for [T; N] {
impl<T> Default for Stack<T> {
impl<T> Now<T> {
impl<T> Stack<T> {
impl<T> std::ops::Deref for Stack<T> {
impl<T> Undo for Now<T> {
impl<T> Undo for Row<T> {
impl<T> Undo for Stack<T> {
macro_rules! and_defaults {
macro_rules! kept {
macro_rules! undone {
pub struct Flag(pub bool);
pub struct Lists<K, T>(Map<K, Vec<T>>, Vec<K>);
pub struct Now<T>(T, Vec<T>);
pub struct Number(pub u64);
pub struct Once<K>(Set<K>, Vec<K>);
pub struct Row<T>(Vec<T>, Vec<(u32, T)>);
pub struct Stack<T>(Vec<T>);
pub struct Table<K, V>(Map<K, V>, Vec<(K, Option<V>)>);
pub trait Undo {
pub type Marks = Vec<u64>;
pub(crate) use and_defaults;
pub(crate) use kept;
pub(crate) use undone;
use antt_values::{Map, Set};
use std::hash::Hash;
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
