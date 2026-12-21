// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Values as bytes and back. Numbers are written seven bits a byte, lowest first.

use crate::syntax::Item;
use std::collections::BTreeMap;

/// The bytes of a key: an item is its number among those cited, and a place is left out or counted from `from`.
#[derive(Default)]
pub struct Keyed {
    pub bytes: Vec<u8>,
    pub from: Option<u32>,
    pub cited: Vec<Item>,
    pub(crate) numbers: BTreeMap<Item, u32>,
}

pub trait Bytes: Sized {
    fn put(&self, w: &mut Vec<u8>);
    /// What holds an item or a place passes this on.
    fn key(&self, w: &mut Keyed) {
        self.put(&mut w.bytes)
    }
    /// `None`: the bytes end early, or are no such value.
    fn take(r: &mut &[u8]) -> Option<Self>;
}

impl Bytes for u8 {
    fn put(&self, w: &mut Vec<u8>) {
        w.push(*self)
    }
    fn take(r: &mut &[u8]) -> Option<u8> {
        let (first, rest) = r.split_first()?;
        *r = rest;
        Some(*first)
    }
}

impl Bytes for u64 {
    fn put(&self, w: &mut Vec<u8>) {
        let mut n = *self;
        while n >= 0x80 {
            w.push(n as u8 | 0x80);
            n >>= 7;
        }
        w.push(n as u8)
    }
    fn take(r: &mut &[u8]) -> Option<u64> {
        let (mut n, mut shift) = (0u64, 0u32);
        loop {
            let byte = u8::take(r)?;
            n |= u64::from(byte & 0x7f).checked_shl(shift)?;
            if byte < 0x80 {
                return Some(n);
            }
            shift += 7;
        }
    }
}

impl Bytes for u32 {
    fn put(&self, w: &mut Vec<u8>) {
        u64::from(*self).put(w)
    }
    fn take(r: &mut &[u8]) -> Option<u32> {
        u64::take(r)?.try_into().ok()
    }
}

impl Bytes for usize {
    fn put(&self, w: &mut Vec<u8>) {
        (*self as u64).put(w)
    }
    fn take(r: &mut &[u8]) -> Option<usize> {
        u64::take(r)?.try_into().ok()
    }
}

impl Bytes for bool {
    fn put(&self, w: &mut Vec<u8>) {
        w.push(u8::from(*self))
    }
    fn take(r: &mut &[u8]) -> Option<bool> {
        Some(u8::take(r)? != 0)
    }
}

impl Bytes for String {
    fn put(&self, w: &mut Vec<u8>) {
        self.len().put(w);
        w.extend_from_slice(self.as_bytes())
    }
    fn take(r: &mut &[u8]) -> Option<String> {
        let len = usize::take(r)?;
        let (text, rest) = r.split_at_checked(len)?;
        *r = rest;
        String::from_utf8(text.to_vec()).ok()
    }
}

impl Bytes for std::sync::Arc<str> {
    fn put(&self, w: &mut Vec<u8>) {
        self.len().put(w);
        w.extend_from_slice(self.as_bytes())
    }
    fn take(r: &mut &[u8]) -> Option<std::sync::Arc<str>> {
        String::take(r).map(Into::into)
    }
}

impl<T: Bytes> Bytes for Vec<T> {
    fn put(&self, w: &mut Vec<u8>) {
        self.len().put(w);
        self.iter().for_each(|it| it.put(w))
    }
    fn key(&self, w: &mut Keyed) {
        self.len().key(w);
        self.iter().for_each(|it| it.key(w))
    }
    fn take(r: &mut &[u8]) -> Option<Vec<T>> {
        (0..usize::take(r)?).map(|_| T::take(r)).collect()
    }
}

impl<T: Bytes> Bytes for std::sync::Arc<[T]> {
    fn put(&self, w: &mut Vec<u8>) {
        self.len().put(w);
        self.iter().for_each(|it| it.put(w))
    }
    fn key(&self, w: &mut Keyed) {
        self.len().key(w);
        self.iter().for_each(|it| it.key(w))
    }
    fn take(r: &mut &[u8]) -> Option<std::sync::Arc<[T]>> {
        Vec::take(r).map(Into::into)
    }
}

impl<T: Bytes> Bytes for Box<T> {
    fn put(&self, w: &mut Vec<u8>) {
        (**self).put(w)
    }
    fn key(&self, w: &mut Keyed) {
