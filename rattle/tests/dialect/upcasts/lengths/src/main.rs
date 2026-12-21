












        3
        4
        5
        let _: &dyn Base = &A(1) as &dyn Both;
        let _: &dyn Base = &A(1) as &dyn Both;
        let _: &dyn Other = &A(1) as &dyn Both;
        self.0 as usize
        self.0 as usize + 100
    (bytes.len(), other.other())
    2
    fn base(&self) -> usize {
    fn base(&self) -> usize;
    fn other(&self) -> usize {
    fn other(&self) -> usize;
    let _: &dyn Base = &A(1) as &dyn Both;
    let bytes = [0u8; {
    let five = given::<{
    let other: &dyn Other = both;
    N
    println!("{:?} {}", beside::<u64>(&A(7)), A(9).base());
    println!("{} {} {five}", PAIR.len(), Kind::Third as u8);
    Third = {
    }
    }
    },
    }>();
    }];
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Upcasts in a length, a discriminant and a const argument.
/// Its own upcast and its length's are to different traits.
const PAIR: [u8; {
enum Kind {
fn beside<T>(both: &dyn Both) -> (usize, usize) {
fn given<const N: usize>() -> usize {
fn main() {
impl Base for A {
impl Both for A {}
impl Other for A {
struct A(u8);
trait Base {
trait Both: Base + Other {}
trait Other {
}
}
}
}
}
}
}
}
}] = [1, 2];
