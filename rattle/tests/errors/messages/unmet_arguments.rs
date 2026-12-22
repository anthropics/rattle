





// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
impl Narrow for u16 {}
impl Takes<u32> for u16 {}
impl<T> Lends<T> for u16 {}
trait Lends<T>: for<'a> Takes<&'a Self> + Sized {}
trait Narrow: Takes<u8> {}
trait Takes<A> {}
