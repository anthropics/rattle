




















                        $($($crate::bytes::Bytes::key($a, w);)*)?
                        $($($crate::bytes::Bytes::key($f, w);)*)?
                        $($($crate::bytes::Bytes::put($a, w);)*)?
                        $($($crate::bytes::Bytes::put($f, w);)*)?
                        $($(let $a = $crate::bytes::Bytes::take(r)?;)*)?
                        $($(let $f = $crate::bytes::Bytes::take(r)?;)*)?
                        $t::$v $(($($a),*))? $({ $($f),* })?
                        w.bytes.push($k);
                        w.push($k);
                    $($k => {
                    $($t::$v $(($($a),*))? $({ $($f),* })? => {
                    $($t::$v $(($($a),*))? $({ $($f),* })? => {
                    _ => return None,
                    })*
                    })*
                    })*
                $($crate::bytes::Bytes::key($f, w);)*
                $($crate::bytes::Bytes::key($f, w);)*
                $($crate::bytes::Bytes::put($f, w);)*
                $($crate::bytes::Bytes::put($f, w);)*
                $(let $f = $crate::bytes::Bytes::take(r)?;)*
                let $t { $($f),* } = self;
                let $t { $($f),* } = self;
                let $t($($f),*) = self;
                let $t($($f),*) = self;
                match self {
                match self {
                return Some(n);
                Some($t { $($f: $crate::bytes::Bytes::take(r)?),* })
                Some($t($($f),*))
                Some(match <u8 as $crate::bytes::Bytes>::take(r)? {
                }
                }
                })
            fn key(&self, w: &mut $crate::bytes::Keyed) {
            fn key(&self, w: &mut $crate::bytes::Keyed) {
            fn key(&self, w: &mut $crate::bytes::Keyed) {
            fn put(&self, w: &mut Vec<u8>) {
            fn put(&self, w: &mut Vec<u8>) {
            fn put(&self, w: &mut Vec<u8>) {
            fn take(r: &mut &[u8]) -> Option<$t> {
            fn take(r: &mut &[u8]) -> Option<$t> {
            fn take(r: &mut &[u8]) -> Option<$t> {
            if byte < 0x80 {
            let byte = u8::take(r)?;
            n >>= 7;
            n |= u64::from(byte & 0x7f).checked_shl(shift)?;
            None
            shift += 7;
            Some(T::take(r)?)
            w.push(n as u8 | 0x80);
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
        (**self).key(w)
        (**self).put(w)
        (*self as u64).put(w)
        (0..usize::take(r)?).map(|_| T::take(r)).collect()
        *r = rest;
        *r = rest;
        all?.try_into().ok()
        impl $crate::bytes::Bytes for $t {
        impl $crate::bytes::Bytes for $t {
        impl $crate::bytes::Bytes for $t {
        let (first, rest) = r.split_first()?;
        let (mut n, mut shift) = (0u64, 0u32);
        let (text, rest) = r.split_at_checked(len)?;
        let all: Option<Vec<T>> = (0..N).map(|_| T::take(r)).collect();
        let len = usize::take(r)?;
        let mut n = *self;
        loop {
        self.0.key(w);
        self.0.key(w);
        self.0.put(w);
        self.0.put(w);
        self.1.key(w)
        self.1.key(w);
        self.1.put(w)
        self.1.put(w);
        self.2.key(w)
        self.2.put(w)
        self.is_some().key(w);
        self.is_some().put(w);
        self.iter().for_each(|it| it.key(w))
        self.iter().for_each(|it| it.key(w))
        self.iter().for_each(|it| it.key(w))
        self.iter().for_each(|it| it.key(w))
        self.iter().for_each(|it| it.put(w))
        self.iter().for_each(|it| it.put(w))
        self.iter().for_each(|it| it.put(w))
        self.iter().for_each(|it| it.put(w))
        self.len().key(w);
        self.len().key(w);
        self.len().put(w);
        self.len().put(w);
        self.len().put(w);
        self.len().put(w);
        self.put(&mut w.bytes)
        Some((A::take(r)?, B::take(r)?))
        Some((A::take(r)?, B::take(r)?, C::take(r)?))
        Some(*first)
        Some(if bool::take(r)? {
        Some(u8::take(r)? != 0)
        String::from_utf8(text.to_vec()).ok()
        String::take(r).map(Into::into)
        T::take(r).map(Box::new)
        u64::from(*self).put(w)
        u64::take(r)?.try_into().ok()
        u64::take(r)?.try_into().ok()
        Vec::take(r).map(Into::into)
        w.extend_from_slice(self.as_bytes())
        w.extend_from_slice(self.as_bytes())
        w.push(*self)
        w.push(n as u8)
        w.push(u8::from(*self))
        while n >= 0x80 {
        }
        }
        }
        }
        }
        } else {
        })
    ($t:ident ($($f:ident),*)) => {
    ($t:ident { $($f:ident),* $(,)? }) => {
    ($t:ident { $($k:literal $v:ident $(($($a:ident),*))? $({ $($f:ident),* })?),* $(,)? }) => {
    /// `None`: the bytes end early, or are no such value.
    /// What holds an item or a place passes this on.
    fn key(&self, w: &mut Keyed) {
    fn key(&self, w: &mut Keyed) {
    fn key(&self, w: &mut Keyed) {
    fn key(&self, w: &mut Keyed) {
    fn key(&self, w: &mut Keyed) {
    fn key(&self, w: &mut Keyed) {
    fn key(&self, w: &mut Keyed) {
    fn key(&self, w: &mut Keyed) {
    fn put(&self, w: &mut Vec<u8>) {
    fn put(&self, w: &mut Vec<u8>) {
    fn put(&self, w: &mut Vec<u8>) {
    fn put(&self, w: &mut Vec<u8>) {
    fn put(&self, w: &mut Vec<u8>) {
    fn put(&self, w: &mut Vec<u8>) {
    fn put(&self, w: &mut Vec<u8>) {
    fn put(&self, w: &mut Vec<u8>) {
    fn put(&self, w: &mut Vec<u8>) {
    fn put(&self, w: &mut Vec<u8>) {
    fn put(&self, w: &mut Vec<u8>) {
    fn put(&self, w: &mut Vec<u8>) {
    fn put(&self, w: &mut Vec<u8>) {
    fn put(&self, w: &mut Vec<u8>) {
    fn put(&self, w: &mut Vec<u8>);
    fn take(r: &mut &[u8]) -> Option<(A, B)> {
    fn take(r: &mut &[u8]) -> Option<(A, B, C)> {
    fn take(r: &mut &[u8]) -> Option<[T; N]> {
    fn take(r: &mut &[u8]) -> Option<bool> {
    fn take(r: &mut &[u8]) -> Option<Box<T>> {
    fn take(r: &mut &[u8]) -> Option<Option<T>> {
    fn take(r: &mut &[u8]) -> Option<Self>;
    fn take(r: &mut &[u8]) -> Option<std::sync::Arc<[T]>> {
    fn take(r: &mut &[u8]) -> Option<std::sync::Arc<str>> {
    fn take(r: &mut &[u8]) -> Option<String> {
    fn take(r: &mut &[u8]) -> Option<u32> {
    fn take(r: &mut &[u8]) -> Option<u64> {
    fn take(r: &mut &[u8]) -> Option<u8> {
    fn take(r: &mut &[u8]) -> Option<usize> {
    fn take(r: &mut &[u8]) -> Option<Vec<T>> {
    pub bytes: Vec<u8>,
    pub cited: Vec<Item>,
    pub from: Option<u32>,
    pub(crate) numbers: BTreeMap<Item, u32>,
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
#[macro_export]
#[macro_export]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Values as bytes and back. Numbers are written seven bits a byte, lowest first.
/// `bytes_enum!(E { 0 A, 1 B(a, b), 2 C { x } })`: a byte for the variant, then its fields.
/// `bytes_struct!(S { a, b })` or `bytes_struct!(S(a))`: the fields in this order.
/// The bytes of a key: an item is its number among those cited, and a place is left out or counted from `from`.
impl Bytes for bool {
impl Bytes for std::sync::Arc<str> {
impl Bytes for String {
impl Bytes for u32 {
impl Bytes for u64 {
impl Bytes for u8 {
impl Bytes for usize {
impl<A: Bytes, B: Bytes, C: Bytes> Bytes for (A, B, C) {
impl<A: Bytes, B: Bytes> Bytes for (A, B) {
impl<T: Bytes, const N: usize> Bytes for [T; N] {
impl<T: Bytes> Bytes for Box<T> {
impl<T: Bytes> Bytes for Option<T> {
impl<T: Bytes> Bytes for std::sync::Arc<[T]> {
impl<T: Bytes> Bytes for Vec<T> {
macro_rules! bytes_enum {
macro_rules! bytes_struct {
pub struct Keyed {
pub trait Bytes: Sized {
pub use {bytes_enum, bytes_struct};
use crate::syntax::Item;
use std::collections::BTreeMap;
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
