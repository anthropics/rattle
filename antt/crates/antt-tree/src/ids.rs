







    Data,
    Def,
    pub con: u32,
    pub data: u32,
    pub data: u32,
    pub n: u64,
    pub params: Vec<(u32, u64)>,
    pub sort: u32,
    Record,
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[derive(Clone, PartialEq, Eq, Hash, Debug, Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Numbers that all parts share. They are numbers of one run: no verdict or term may hang on their order, and no key of the cache holds
//! them.
/// A constructor, numbered through its declaration.
/// A kernel item by its id on the wire.
/// A sort of a data declaration.
/// As on the wire: the largest of `n` and each parameter plus its offset. Parameters ascend.
/// The wire's three tables of items, in the order of their numbers there.
bytes_enum!(Table { 0 Def, 1 Data, 2 Record });
bytes_struct!(Con { data, con });
bytes_struct!(Level { n, params });
bytes_struct!(Ref(a, b));
bytes_struct!(Sort { data, sort });
pub enum Table {
pub struct Con {
pub struct Level {
pub struct Ref(pub Table, pub u32);
pub struct Sort {
pub use crate::syntax::{Item, Place};
use crate::bytes::{bytes_enum, bytes_struct};
}
}
}
}
