


































































                            $($($crate::wire::Wire::put($field, to)?;)+)?
                            $($($crate::wire::Wire::put($part, to)?;)+)?
                            $crate::wire::Wire::put(&(Listed::$variant as u32), to)?;
                            ::std::option::Option::Some(())
                        #[allow(unreachable_patterns)]
                        $($(let $field = $crate::wire::Wire::take(from)?;)+)?
                        $($(let $part = $crate::wire::Wire::take(from)?;)+)?
                        $(Self::$variant $(($($part),+))? $({ $($field),+ })? => {
                        _ => ::std::option::Option::None,
                        return ::std::option::Option::Some(Self::$variant $(($($part),+))? $({ $($field),+ })?);
                        })+
                    $(if which == Listed::$variant as u32 {
                    ::std::option::Option::None
                    let which: u32 = $crate::wire::Wire::take(from)?;
                    match self {
                    }
                    })+
                $($crate::wire::Wire::put($field, to)?;)+
                $($crate::wire::Wire::put($field, to)?;)+
                $($variant),+
                $(let $field = $crate::wire::Wire::take(from)?;)+
                ::std::option::Option::None
                ::std::option::Option::None
                ::std::option::Option::Some(())
                ::std::option::Option::Some(())
                ::std::option::Option::Some(Self { $($field: $crate::wire::Wire::take(from)?),+ })
                ::std::option::Option::Some(Self($($field),+))
                below: vec![below],
                fn put(&self, to: &mut $crate::wire::Out) -> ::std::option::Option<()> {
                fn take(from: &mut $crate::wire::In<'_>) -> ::std::option::Option<Self> {
                let carried = $carried(self);
                let Self { $($field),+ } = ::std::borrow::Borrow::<Self>::borrow(&carried);
                let Self($($field),+) = self;
                list.push(T::take(from)?);
                name: "x".into(),
                Some(from.text()?.to_string().into())
                to.text(self)
                u64::take(from)?.try_into().ok()
                u64::try_from(*self).ok()?.put(to)
                }
                }
            (0..depth).fold(Tree::Leaf(0, 0), |below, _| Tree::Fork {
            // (no more room than the bytes could fill)
            below,
            enum Listed {
            false => Some(None),
            fn put(&self, _: &mut $crate::wire::Out) -> ::std::option::Option<()> {
            fn put(&self, to: &mut $crate::wire::Out) -> ::std::option::Option<()> {
            fn put(&self, to: &mut $crate::wire::Out) -> ::std::option::Option<()> {
            fn put(&self, to: &mut Out) -> Option<()> {
            fn put(&self, to: &mut Out) -> Option<()> {
            fn take(_: &mut $crate::wire::In<'_>) -> ::std::option::Option<Self> {
            fn take(from: &mut $crate::wire::In<'_>) -> ::std::option::Option<Self> {
            fn take(from: &mut $crate::wire::In<'_>) -> ::std::option::Option<Self> {
            fn take(from: &mut In<'_>) -> Option<$number> {
            fn take(from: &mut In<'_>) -> Option<$text> {
            for _ in 0..length {
            impl $crate::wire::Wire for $name {
            left >>= 7;
            let mut list = Vec::with_capacity(length.min(from.bytes.len()));
            name: Arc::clone(&name),
            panic!("a fork")
            return number.put(self);
            return self.shared.get(at)?.downcast_ref().cloned();
            Some(list)
            to.bytes.push(left as u8 | 0x80);
            to.one_deeper(|to| T::put(self, to))
            true => T::take(from).map(Some),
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
            })
        $crate::wire!(struct $name as ::std::convert::identity, { $($field),+ });
        &mut self,
        &mut self,
        (from.place()).map(|[start, end]| Span { start, end })
        (start, end).put(self)
        ..Out::default()
        // (a list that claims more than the bytes hold takes no more room than they could fill)
        // (no beginning of the bytes is a value, nor are they with one more)
        0u64.put(self)?;
        [(*self >> 64) as u64, *self as u64].put(to)
        address: usize,
        assert!((0..bytes.len()).all(|n| value_of::<Tree>(&bytes[..n]).is_none()));
        assert!(bytes_of(&deep(DEEPEST - 1)).is_some() && bytes_of(&deep(DEEPEST)).is_none());
        assert!(bytes_of(&vec![Tree::Unlisted]).is_none());
        assert!(matches!(&below[0], Tree::Fork { name: inner, .. } if Arc::ptr_eq(name, inner)));
        assert!(value_of::<Tree>(&[&bytes[..], &[0]].concat()).is_none());
        assert!(value_of::<Vec<u64>>(&bytes_of(&(u64::MAX >> 1)).expect("a number")).is_none());
        assert_eq!(back, tree);
        ByAnItem,
        ByName,
        bytes,
        const _: () = {
        depth: 0,
        Fork { name: Arc<str>, below: Vec<Tree> },
        from.bytes = rest;
        from.list()
        from.list().map(Vec::into_boxed_slice)
        from.list()?.try_into().ok()
        from.one_deeper(T::take).map(Box::new)
        from.shared(|from| from.one_deeper(T::take).map(Arc::new))
        from.shared(|from| Some(from.list()?.into()))
        from.shared(|from| Some(from.text()?.into()))
        if let Some(&number) = self.shared.get(&address) {
        if let Some(at) = usize::take(self)?.checked_sub(1) {
        impl $crate::wire::Wire for $name {
        impl $crate::wire::Wire for $name {
        impl $crate::wire::Wire for $name {
        impl Wire for $number {
        impl Wire for $text {
        Leaf(u64, i128),
        let (its, rest) = from.bytes.split_at(last + 1);
        let (start, end) = Wire::take(self)?;
        let (text, rest) = self.bytes.split_at_checked(length)?;
        let [high, low] = <[u64; 2]>::take(from)?;
        let [start, end] = self.moving.as_ref().map_or(Some(at), |moving| moving(at))?;
        let address = (address, std::any::TypeId::of::<T>());
        let address = Arc::as_ptr(self).cast::<u8>().addr();
        let at = [start, end];
        let back: Tree = value_of(&bytes).expect("read back");
        let bytes = bytes_of(&tree).expect("carried");
        let deep = |depth| {
        let first = *to.texts.entry(Arc::clone(self)).or_insert(address);
        let fork = |below| Tree::Fork {
        let last = from.bytes.iter().take(10).position(|byte| *byte < 0x80)?;
        let leaves = [(0, 0), (127, -1), (128, i128::MIN), (u64::MAX, i128::MAX)];
        let length = usize::take(self)?;
        let length = usize::take(self)?;
        let mut left = *self;
        let name: Arc<str> = "ω".into();
        let taken = take(self)?;
        let tree = fork(vec![fork(leaves.map(|(a, b)| Tree::Leaf(a, b)).into())]);
        let Tree::Fork { name, below } = &back else {
        let value = take(self)?;
        list.len().put(self)?;
        match bool::take(from)? {
        moving,
        moving,
        put(self)?;
        put(self)?;
        put: impl FnOnce(&mut Out) -> Option<()>,
        self.0.put(to)?;
        self.0.put(to)?;
        self.1.put(to)
        self.1.put(to)?;
        self.2.put(to)
        self.as_ref().map_or(Some(()), |it| it.put(to))
        self.bytes = rest;
        self.bytes.extend_from_slice(text.as_bytes());
        self.depth -= 1;
        self.depth -= 1;
        self.depth = Some(self.depth + 1).filter(|depth| *depth <= DEEPEST)?;
        self.depth = Some(self.depth + 1).filter(|depth| *depth <= DEEPEST)?;
        self.is_some().put(to)?;
        self.moving.as_ref().map_or(Some(at), |moving| moving(at))
        self.one_deeper(|from| {
        self.one_deeper(|to| list.iter().try_for_each(|item| item.put(to)))
        self.shared.insert(address, self.shared.len() as u64 + 1);
        self.shared.push(Box::new(Arc::clone(&value)));
        self.tag().put(to)
        Self::of_tag(u8::take(from)?)
        shared: Vec::new(),
        Some(())
        Some(())
        Some(())
        Some(())
        Some((A::take(from)?, B::take(from)?))
        Some((A::take(from)?, B::take(from)?, C::take(from)?))
        Some((its.iter().rev()).fold(0, |n, byte| n << 7 | u64::from(byte & 0x7f)))
        Some((u128::from(high) << 64 | u128::from(low)) as i128)
        Some(taken)
        Some(value)
        std::str::from_utf8(text).ok()
        take: impl FnOnce(&mut Self) -> Option<Arc<T>>,
        text.len().put(self)?;
        to.bytes.push(left as u8);
        to.list(self)
        to.list(self)
        to.list(self)
        to.one_deeper(|to| T::put(self, to))
        to.place([self.start, self.end])
        to.shared::<[T]>(Arc::as_ptr(self).cast::<u8>().addr(), |to| to.list(self))
        to.shared::<str>(first, |to| to.text(self))
        to.shared::<T>(Arc::as_ptr(self).addr(), |to| {
        u8::from(*self).put(to)
        u8::take(from).filter(|n| *n < 2).map(|n| n == 1)
        Unlisted,
        while left >= 0x80 {
        }
        }
        }
        }
        }
        }
        }
        }
        }
        })
        })
        };
        };
        };
        };
    #[derive(Debug, PartialEq)]
    #[test]
    #[test]
    ($($number:ty),+) => {$(
    ($($text:ty),+) => {$(
    (enum $name:ty { $($variant:ident $(($($part:ident),+))? $({ $($field:ident),+ })?),+ $(,)? }) => {
    (never $name:ty) => {
    (struct $name:ident($($field:ident),+)) => {
    (struct $name:ty as $carried:path, { $($field:ident),+ $(,)? }) => {
    (struct $name:ty { $($field:ident),+ $(,)? }) => {
    ) -> Option<()> {
    ) -> Option<Arc<T>> {
    )+};
    )+};
    /// `None`: it holds something that is not carried.
    /// `None`: the bytes are not what [`Wire::put`] wrote, or name something that this end cannot make.
    /// A value that several holders share is written once, and is shared again where it is read.
    /// shared texts go by what they say, so that the bytes do not show which holders happened to share one
    /// the shared values written so far, each with its number: by address and type, since empty lists of several types may lie at one address
    AnnotationMismatch, CofibrationNotEntailed, IllSorted, InvalidSeal, ExpectedVType, ExpectedComposite,
    bytes: &'b [u8],
    bytes: Vec<u8>,
    bytes_moving(value, None)
    depth: u32,
    depth: u32,
    enum antt_bytes::reads::Led {
    enum Tree {
    fn a_value_comes_back_with_its_sharing() {
    fn list<T: Wire>(&mut self) -> Option<Vec<T>> {
    fn list<T: Wire>(&mut self, list: &[T]) -> Option<()> {
    fn one_deeper(&mut self, put: impl FnOnce(&mut Out) -> Option<()>) -> Option<()> {
    fn one_deeper<T>(&mut self, take: impl FnOnce(&mut Self) -> Option<T>) -> Option<T> {
    fn put(&self, to: &mut Out) -> Option<()> {
    fn put(&self, to: &mut Out) -> Option<()> {
    fn put(&self, to: &mut Out) -> Option<()> {
    fn put(&self, to: &mut Out) -> Option<()> {
    fn put(&self, to: &mut Out) -> Option<()> {
    fn put(&self, to: &mut Out) -> Option<()> {
    fn put(&self, to: &mut Out) -> Option<()> {
    fn put(&self, to: &mut Out) -> Option<()> {
    fn put(&self, to: &mut Out) -> Option<()> {
    fn put(&self, to: &mut Out) -> Option<()> {
    fn put(&self, to: &mut Out) -> Option<()> {
    fn put(&self, to: &mut Out) -> Option<()> {
    fn put(&self, to: &mut Out) -> Option<()> {
    fn put(&self, to: &mut Out) -> Option<()> {
    fn put(&self, to: &mut Out) -> Option<()> {
    fn put(&self, to: &mut Out) -> Option<()>;
    fn shared<T: ?Sized + 'static>(
    fn shared<T: ?Sized + 'static>(
    fn take(from: &mut In<'_>) -> Option<(A, B)> {
    fn take(from: &mut In<'_>) -> Option<(A, B, C)> {
    fn take(from: &mut In<'_>) -> Option<[T; N]> {
    fn take(from: &mut In<'_>) -> Option<Arc<[T]>> {
    fn take(from: &mut In<'_>) -> Option<Arc<str>> {
    fn take(from: &mut In<'_>) -> Option<Arc<T>> {
    fn take(from: &mut In<'_>) -> Option<bool> {
    fn take(from: &mut In<'_>) -> Option<Box<[T]>> {
    fn take(from: &mut In<'_>) -> Option<Box<T>> {
    fn take(from: &mut In<'_>) -> Option<i128> {
    fn take(from: &mut In<'_>) -> Option<Option<T>> {
    fn take(from: &mut In<'_>) -> Option<Self> {
    fn take(from: &mut In<'_>) -> Option<Self> {
    fn take(from: &mut In<'_>) -> Option<Self>;
    fn take(from: &mut In<'_>) -> Option<u64> {
    fn take(from: &mut In<'_>) -> Option<Vec<T>> {
    fn text(&mut self) -> Option<&'b str> {
    fn text(&mut self, text: &str) -> Option<()> {
    fn what_is_not_listed_or_nests_too_deep_is_not_carried() {
    IndexMismatch, InvalidLiteral, Internal, ResourceLimit, ExpectedDimension, ExpectedCofibration, NotKan, BoundaryMismatch, ExpectedPath, ExtBoundaryScope,
    InvalidRecordType, FieldMismatch, UnknownField, CannotInfer, TypeMismatch, NotYetSupported, InvalidSignature, UnknownData, ExpectedDataType, ConstructorArity,
    let mut from = In {
    let mut to = Out {
    MetaInKernel, UnboundVariable, UnknownDefinition, LevelArity, LevelScope, LevelTooLarge, DuplicateDefinition, ExpectedType, ExpectedFunction, ExpectedRecord,
    moving: Option<Moving>,
    moving: Option<Moving>,
    pub fn place(&mut self) -> Option<[u32; 2]> {
    pub fn place(&mut self, at: [u32; 2]) -> Option<()> {
    shared: Map<(usize, std::any::TypeId), u64>,
    shared: Vec<Box<dyn std::any::Any>>,
    Some(to.bytes)
    T::take(&mut from).filter(|_| from.bytes.is_empty())
    texts: TextMap<Arc<str>, usize>,
    use super::*;
    value.put(&mut to)?;
    value_moving(bytes, None)
    wire!(enum Tree { Leaf(a, b), Fork { name, below } });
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
    }
    }
    }
    }
    }
    }
    };
    };
    };
    };
    };
    };
    };
#[cfg(test)]
#[derive(Default)]
#[macro_export]
);
// (of the limits, those that a task meets at the same place in every run)
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! [`wire!`](crate::wire!) writes the two directions for a type from one list of its fields or variants.
//! A value as bytes, for a later run of the same build. So this is no format: it
//! changes with the types, and whoever stores it does so under the build's id.
/// [`bytes_of`] read back. `None` too if bytes are left over.
/// [`bytes_of`], with each place put through `moving`.
/// [`value_of`], with each place put through `moving`.
/// `enum T { A, B(x, y), C { f } }`: its variants; a value of a variant that the list lacks is not carried. `never T`: no value of it is carried.
/// `struct T as f, { a, b }`: what `f` makes of a value is written in its place.
/// How deep boxes, lists and shared values may nest. What nests deeper is not carried.
/// Seven bits to a byte, the lowest first; the eighth says that more follow.
/// What becomes of each place in a value, a pair of numbers, on its way out or in. `None`: the value is not carried.
/// What can be written as bytes and read back.
/// Writes [`Wire`] for a type. `struct T { a, b }` and `struct T(a, b)`: all its fields, which the compiler holds the list to (a tuple's fields get any names).
as_a_text!(String, Box<str>, std::borrow::Cow<'static, str>);
as_a_u64!(u8, u32, usize);
const DEEPEST: u32 = 48;
impl Out {
impl Wire for antt_bytes::reads::ReadKind {
impl Wire for Arc<str> {
impl Wire for bool {
impl Wire for i128 {
impl Wire for Span {
impl Wire for u64 {
impl<'b> In<'b> {
impl<A: Wire, B: Wire, C: Wire> Wire for (A, B, C) {
impl<A: Wire, B: Wire> Wire for (A, B) {
impl<T: Wire + 'static> Wire for Arc<[T]> {
impl<T: Wire + 'static> Wire for Arc<T> {
impl<T: Wire, const N: usize> Wire for [T; N] {
impl<T: Wire> Wire for Box<[T]> {
impl<T: Wire> Wire for Box<T> {
impl<T: Wire> Wire for Option<T> {
impl<T: Wire> Wire for Vec<T> {
macro_rules! as_a_text {
macro_rules! as_a_u64 {
macro_rules! wire {
mod tests {
pub fn bytes_moving<T: Wire>(value: &T, moving: Option<Moving>) -> Option<Vec<u8>> {
pub fn bytes_of<T: Wire>(value: &T) -> Option<Vec<u8>> {
pub fn value_moving<T: Wire>(bytes: &[u8], moving: Option<Moving>) -> Option<T> {
pub fn value_of<T: Wire>(bytes: &[u8]) -> Option<T> {
pub struct In<'b> {
pub struct Out {
pub trait Wire: Sized {
pub type Moving = Box<dyn Fn([u32; 2]) -> Option<[u32; 2]>>;
use antt_bytes::span::{Handle, Span};
use crate::hashed::{Map, TextMap};
use std::sync::Arc;
wire!(
wire!(enum antt_terms::ErrorKind {
wire!(enum antt_terms::store::Resource { Steps, Toil });
wire!(struct antt_bytes::reads::Walked { module, at, by });
wire!(struct antt_terms::store::ResourceLimitExceeded { resource, bytes, limit, steps });
wire!(struct Handle(number));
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
});
