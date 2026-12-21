

























        let _other = (&value).clone();
        let value = $value;
        Rc::strong_count(&value.0)
    #[default]
    ($value:expr) => {{
    First,
    let _both = vec![Linked::<Cloned>(Some(last.clone())); 2];
    let last = Rc::new(Linked::<Cloned>(None));
    println!("{:?}", Renamed::default());
    println!("{}", count_after_clone!(Aliased::<Cloned>(Rc::new(Unique), 1)));
    println!("{}", count_after_clone!(InArgument::<Cloned>(Rc::new(Unique))));
    println!("{}", count_after_clone!(InQualifier::<Cloned>(Rc::new(1))));
    println!("{}", count_after_clone!(Qualified::<Cloned>(Rc::new(Unique), 1, None)));
    println!("{}", count_after_clone!(UnderBinder::<Cloned>(Rc::new(PhantomData))));
    println!("{}", count_after_clone!(UnderBinder::<u8>(Rc::new(PhantomData))));
    println!("{}", NamesItself(Cell::new(4u8)).clone().0.get());
    println!("{}", Rc::strong_count(&last));
    Second,
    type Inner = Unique;
    type Inner: Inner;
    type Leaf = u8;
    type Leaf;
    type Lent<'a> = &'a u8;
    type Lent<'a> = Unique;
    type Lent<'a>;
    type Plain = u8;
    type Plain;
    type Shared<X> = Rc<X>;
    type Shared<X>;
    }};
#[derive(Clone)]
#[derive(Clone)]
#[derive(Clone)]
#[derive(Clone)]
#[derive(Clone)]
#[derive(Clone)]
#[derive(Clone)]
#[derive(Clone)]
#[derive(Clone, Debug)]
#[derive(Debug, Fresh)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! A derive asks its trait of each type parameter and each `T::Name`, and of nothing else.
//! Where the impl doesn't apply, `(&value).clone()` copies the reference, and the count stays at 1.
enum Renamed {
fn main() {
impl Inner for Unique {
impl Lends for Cloned {
impl Lends for u8 {
impl Outer for Cloned {
impl<Whole> Fits<Whole> for u8 {}
macro_rules! count_after_clone {
struct Aliased<T: Outer>(Rc<InnerOf<T>>, T::Plain);
struct Cloned;
struct Fixed<'a, T: Iterator<Item = &'static str>>(T, Option<T::Item>, &'a str);
struct InArgument<T: Outer>(T::Shared<T::Inner>);
struct InQualifier<T: Outer>(Rc<<T::Inner as Inner>::Leaf>);
struct Linked<T: Outer>(Option<T::Shared<Self>>);
struct NamesItself<T: Copy + Fits<Self>>(Cell<T>);
struct Qualified<T: Outer>(Rc<<T as Outer>::Inner>, T::Plain, Option<T::Plain>);
struct UnderBinder<T: Lends>(Rc<PhantomData<for<'a> fn(T::Lent<'a>)>>);
struct Unique;
trait Fits<Whole> {}
trait Inner {
trait Lends {
trait Outer {
type InnerOf<T> = <T as Outer>::Inner;
use std::cell::Cell;
use std::default::Default as Fresh;
use std::marker::PhantomData;
use std::rc::Rc;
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
