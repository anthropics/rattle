// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A value as bytes, for a later run of the same build. So this is no format: it
//! changes with the types, and whoever stores it does so under the build's id.
//!
//! [`wire!`](crate::wire!) writes the two directions for a type from one list of its fields or variants.

use crate::hashed::{Map, TextMap};
use antt_bytes::span::{Handle, Span};
use std::sync::Arc;

/// What can be written as bytes and read back.
pub trait Wire: Sized {
    /// `None`: it holds something that is not carried.
    fn put(&self, to: &mut Out) -> Option<()>;
    /// `None`: the bytes are not what [`Wire::put`] wrote, or name something that this end cannot make.
    fn take(from: &mut In<'_>) -> Option<Self>;
}

/// How deep boxes, lists and shared values may nest. What nests deeper is not carried.
const DEEPEST: u32 = 48;

/// What becomes of each place in a value, a pair of numbers, on its way out or in. `None`: the value is not carried.
pub type Moving = Box<dyn Fn([u32; 2]) -> Option<[u32; 2]>>;

#[derive(Default)]
pub struct Out {
    moving: Option<Moving>,
    bytes: Vec<u8>,
    /// the shared values written so far, each with its number: by address and type, since empty lists of several types may lie at one address
    shared: Map<(usize, std::any::TypeId), u64>,
    /// shared texts go by what they say, so that the bytes do not show which holders happened to share one
    texts: TextMap<Arc<str>, usize>,
    depth: u32,
}

pub struct In<'b> {
    moving: Option<Moving>,
    bytes: &'b [u8],
    shared: Vec<Box<dyn std::any::Any>>,
    depth: u32,
}

pub fn bytes_of<T: Wire>(value: &T) -> Option<Vec<u8>> {
    bytes_moving(value, None)
}

/// [`bytes_of`], with each place put through `moving`.
pub fn bytes_moving<T: Wire>(value: &T, moving: Option<Moving>) -> Option<Vec<u8>> {
    let mut to = Out {
        moving,
        ..Out::default()
    };
    value.put(&mut to)?;
    Some(to.bytes)
}

/// [`bytes_of`] read back. `None` too if bytes are left over.
pub fn value_of<T: Wire>(bytes: &[u8]) -> Option<T> {
    value_moving(bytes, None)
}

/// [`value_of`], with each place put through `moving`.
pub fn value_moving<T: Wire>(bytes: &[u8], moving: Option<Moving>) -> Option<T> {
    let mut from = In {
        moving,
        bytes,
        shared: Vec::new(),
        depth: 0,
    };
    T::take(&mut from).filter(|_| from.bytes.is_empty())
}

impl Out {
    pub fn place(&mut self, at: [u32; 2]) -> Option<()> {
        let [start, end] = self.moving.as_ref().map_or(Some(at), |moving| moving(at))?;
        (start, end).put(self)
    }

    fn one_deeper(&mut self, put: impl FnOnce(&mut Out) -> Option<()>) -> Option<()> {
        self.depth = Some(self.depth + 1).filter(|depth| *depth <= DEEPEST)?;
        put(self)?;
        self.depth -= 1;
        Some(())
    }

    fn text(&mut self, text: &str) -> Option<()> {
        text.len().put(self)?;
        self.bytes.extend_from_slice(text.as_bytes());
        Some(())
    }

    fn list<T: Wire>(&mut self, list: &[T]) -> Option<()> {
        list.len().put(self)?;
        self.one_deeper(|to| list.iter().try_for_each(|item| item.put(to)))
    }

    /// A value that several holders share is written once, and is shared again where it is read.
    fn shared<T: ?Sized + 'static>(
        &mut self,
        address: usize,
        put: impl FnOnce(&mut Out) -> Option<()>,
    ) -> Option<()> {
        let address = (address, std::any::TypeId::of::<T>());
        if let Some(&number) = self.shared.get(&address) {
            return number.put(self);
        }
        0u64.put(self)?;
        put(self)?;
        self.shared.insert(address, self.shared.len() as u64 + 1);
        Some(())
    }
}

impl<'b> In<'b> {
    pub fn place(&mut self) -> Option<[u32; 2]> {
        let (start, end) = Wire::take(self)?;
        let at = [start, end];
        self.moving.as_ref().map_or(Some(at), |moving| moving(at))
    }

    fn one_deeper<T>(&mut self, take: impl FnOnce(&mut Self) -> Option<T>) -> Option<T> {
        self.depth = Some(self.depth + 1).filter(|depth| *depth <= DEEPEST)?;
        let taken = take(self)?;
        self.depth -= 1;
        Some(taken)
    }

    fn text(&mut self) -> Option<&'b str> {
        let length = usize::take(self)?;
        let (text, rest) = self.bytes.split_at_checked(length)?;
        self.bytes = rest;
        std::str::from_utf8(text).ok()
    }

    fn list<T: Wire>(&mut self) -> Option<Vec<T>> {
        let length = usize::take(self)?;
        self.one_deeper(|from| {
            // (no more room than the bytes could fill)
            let mut list = Vec::with_capacity(length.min(from.bytes.len()));
            for _ in 0..length {
                list.push(T::take(from)?);
            }
            Some(list)
        })
    }

    fn shared<T: ?Sized + 'static>(
        &mut self,
        take: impl FnOnce(&mut Self) -> Option<Arc<T>>,
    ) -> Option<Arc<T>> {
        if let Some(at) = usize::take(self)?.checked_sub(1) {
            return self.shared.get(at)?.downcast_ref().cloned();
        }
        let value = take(self)?;
        self.shared.push(Box::new(Arc::clone(&value)));
        Some(value)
    }
}

/// Seven bits to a byte, the lowest first; the eighth says that more follow.
impl Wire for u64 {
    fn put(&self, to: &mut Out) -> Option<()> {
        let mut left = *self;
        while left >= 0x80 {
            to.bytes.push(left as u8 | 0x80);
            left >>= 7;
        }
        to.bytes.push(left as u8);
        Some(())
    }

    fn take(from: &mut In<'_>) -> Option<u64> {
        let last = from.bytes.iter().take(10).position(|byte| *byte < 0x80)?;
        let (its, rest) = from.bytes.split_at(last + 1);
        from.bytes = rest;
        Some((its.iter().rev()).fold(0, |n, byte| n << 7 | u64::from(byte & 0x7f)))
    }
}

macro_rules! as_a_u64 {
    ($($number:ty),+) => {$(
        impl Wire for $number {
            fn put(&self, to: &mut Out) -> Option<()> {
                u64::try_from(*self).ok()?.put(to)
            }

            fn take(from: &mut In<'_>) -> Option<$number> {
                u64::take(from)?.try_into().ok()
            }
        }
    )+};
}
as_a_u64!(u8, u32, usize);

impl Wire for bool {
    fn put(&self, to: &mut Out) -> Option<()> {
        u8::from(*self).put(to)
    }

    fn take(from: &mut In<'_>) -> Option<bool> {
        u8::take(from).filter(|n| *n < 2).map(|n| n == 1)
    }
}

impl Wire for i128 {
    fn put(&self, to: &mut Out) -> Option<()> {
        [(*self >> 64) as u64, *self as u64].put(to)
    }

    fn take(from: &mut In<'_>) -> Option<i128> {
        let [high, low] = <[u64; 2]>::take(from)?;
        Some((u128::from(high) << 64 | u128::from(low)) as i128)
    }
}

macro_rules! as_a_text {
    ($($text:ty),+) => {$(
        impl Wire for $text {
            fn put(&self, to: &mut Out) -> Option<()> {
                to.text(self)
            }

            fn take(from: &mut In<'_>) -> Option<$text> {
                Some(from.text()?.to_string().into())
            }
        }
    )+};
}
as_a_text!(String, Box<str>, std::borrow::Cow<'static, str>);

impl Wire for Arc<str> {
    fn put(&self, to: &mut Out) -> Option<()> {
        let address = Arc::as_ptr(self).cast::<u8>().addr();
        let first = *to.texts.entry(Arc::clone(self)).or_insert(address);
        to.shared::<str>(first, |to| to.text(self))
    }

    fn take(from: &mut In<'_>) -> Option<Arc<str>> {
        from.shared(|from| Some(from.text()?.into()))
    }
}

impl Wire for antt_bytes::reads::ReadKind {
    fn put(&self, to: &mut Out) -> Option<()> {
        self.tag().put(to)
    }

    fn take(from: &mut In<'_>) -> Option<Self> {
        Self::of_tag(u8::take(from)?)
    }
}

impl<T: Wire + 'static> Wire for Arc<[T]> {
