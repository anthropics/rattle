

















            ($less$minus) => { "two" };
            (<-) => { "one" };
        macro_rules! defined {
        }
    ($($all:tt)*) => { sign![$($all)*] };
    ($($item:ident)~*) => { [$(stringify!($item)),*] };
    ($first:tt $($rest:tt)*) => { 1 + count!($($rest)*) };
    ($group:tt) => { sign! $group };
    ($less:tt $_name:ident $minus:tt) => {
    ($less:tt $_name:ident $minus:tt) => { (sign![$less$minus], sign![$less-], sign![<$minus]) };
    ($less:tt $_name:ident $minus:tt) => { stringify!($less$minus) };
    ($less:tt $_name:ident $minus:tt) => { through!(($less$minus)) };
    ($name:ident <- $value:expr) => { $name = $value };
    ($other:tt $value:expr) => { "other" };
    ($ty:ty) => { size_of::<$ty>() };
    () => { (sign![<-], sign![...], sign![< -], count!(<- ... ~)) };
    () => { 0 };
    (< $value:expr) => { "less" };
    [.. .] => { "range, dot" };
    [...] => { "ellipsis" };
    [..] => { "range" };
    [< -] => { "less, minus" };
    [<-] => { "arrow" };
    [<< -] => { "shift, minus" };
    [<] => { "less" };
    [~] => { "tilde" };
    assign!(total <- 2 + 3);
    let total;
    println!("{:?} {}", put_together!(<x -), in_group!(<x -));
    println!("{:?} {}", tildes!(a ~ b ~ c), of_type!(Signed<-1>));
    println!("{:?}", from_rules!());
    println!("{total} {} {}", after_less!(< -1), after_less!(<-1));
    println!("{} {} {} {} {}", sign![..], sign![<], sign![.. .], sign![< -], sign![<<-]);
    println!("{} {} {}", count!(... <- ~), count!(.. . < -), count!(a...b<-c));
    println!("{} {} {}", passed_on!(...), passed_on!(<-), passed_on!(< -));
    println!("{} {} {}", sign![...], sign![<-], sign![~]);
    println!("{} {}", defined!(< -), defined!(<-));
    println!("{} {}", stringify!(a...b < - .. .), shown!(<x -));
    println!("{}", stringify!(a <- b ... ~c));
    };
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Tokens that meet only here stay apart.
//! `...`, `<-` and `~` are each one token to a macro.
defines!(<x -);
fn main() {
macro_rules! after_less {
macro_rules! assign {
macro_rules! count {
macro_rules! defines {
macro_rules! from_rules {
macro_rules! in_group {
macro_rules! of_type {
macro_rules! passed_on {
macro_rules! put_together {
macro_rules! shown {
macro_rules! sign {
macro_rules! through {
macro_rules! tildes {
struct Signed<const N: i8>;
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
