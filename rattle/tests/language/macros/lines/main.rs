
















            fn inner() -> Place { here!() }
            label!())
            line
        "{} {}",
        () => { line!() };
        ),
        [inner(), here!()]
        call!(
        column!()
        concat!(line!(), " ",
        fn $name() -> [Place; 3] { [$called!(), $value, here!()] }
        fn from_trees() -> Place { $name ! $arguments }
        here!());
        here!());
        label!(), " ",
        line!()
        same! {
        }
    ($($token:tt)*) => { $($token)* };
    ($first:expr, $second:expr) => { [$second, $first] };
    ($name:ident $($rest:tt)*) => { $name $($rest)* };
    ($name:ident) => { $name!() };
    ($name:ident, $called:ident, $value:expr) => {
    ($name:tt ! $arguments:tt) => {
    () => { (line!(), column!()) };
    () => { concat!(line!(), ":", column!()) };
    )
    ));
    );
    const PAIR: [Place; 2] = swapped!(here!(),
    fn with_items() -> [Place; 2] {
    function!(written, here,
    macro_rules! column {
    println!(
    println!("{:?} {:?}", by_name!(here!()), from_trees());
    println!("{:?} {PAIR:?} {:?} {}", written(), with_items(), own_column());
    println!("{:?}", swapped!(here!(), here!()));
    println!(concat!(
    same!(
    }
    }
    };
    };
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `line!` and `column!` give the innermost call in the source that led to them.
by_tree!(here!());
fn main() {
fn own_column() -> u32 {
macro_rules! by_name {
macro_rules! by_tree {
macro_rules! call {
macro_rules! function {
macro_rules! here {
macro_rules! label {
macro_rules! same {
macro_rules! swapped {
same! {
type Place = (u32, u32);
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
