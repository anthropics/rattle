









    ($name:ident) => { let $name = 9; };
    ($s:stmt) => { $s; };
    ($s:stmt) => { last!($s) };
    ($s:stmt) => {{ $s }};
    ($total:ident) => { $total += 1; $total += 2; };
    () => { 5; };
    () => { 6 };
    alone!(bind!(nine));
    last!(add_twice!(total));
    let mut total = 0;
    println!("{:?} {:?} {:?}", last!(five! {}), last!(five!()), passed_on!(five![]));
    println!("{total} {nine}");
    println!("{} {} {}", last!(six! {}), passed_on!(six!()), last!(six!() + 1));
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A macro call that is a whole `$s:stmt` writes statements.
fn main() {
macro_rules! add_twice {
macro_rules! alone {
macro_rules! bind {
macro_rules! five {
macro_rules! last {
macro_rules! passed_on {
macro_rules! six {
}
}
}
}
}
}
}
}
