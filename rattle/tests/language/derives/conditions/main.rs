// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A derive asks its trait of each type parameter and each `T::Name`, and of nothing else.
//!
//! Where the impl doesn't apply, `(&value).clone()` copies the reference, and the count stays at 1.

use std::cell::Cell;
use std::default::Default as Fresh;
use std::marker::PhantomData;
use std::rc::Rc;

trait Outer {
    type Inner: Inner;
    type Plain;
    type Shared<X>;
}

trait Inner {
    type Leaf;
}

#[derive(Clone)]
struct Cloned;

struct Unique;

impl Outer for Cloned {
    type Inner = Unique;
    type Plain = u8;
    type Shared<X> = Rc<X>;
}

impl Inner for Unique {
    type Leaf = u8;
}

type InnerOf<T> = <T as Outer>::Inner;

#[derive(Clone)]
struct InQualifier<T: Outer>(Rc<<T::Inner as Inner>::Leaf>);

#[derive(Clone)]
struct InArgument<T: Outer>(T::Shared<T::Inner>);

#[derive(Clone)]
struct Qualified<T: Outer>(Rc<<T as Outer>::Inner>, T::Plain, Option<T::Plain>);

#[derive(Clone)]
struct Aliased<T: Outer>(Rc<InnerOf<T>>, T::Plain);

#[derive(Clone)]
struct Linked<T: Outer>(Option<T::Shared<Self>>);

