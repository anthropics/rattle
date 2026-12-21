









        impl $name for [u8; 10] {}
        impl $name for [u8; 1] {}
        impl $name for [u8; 2] {}
        impl $name for [u8; 3] {}
        impl $name for [u8; 4] {}
        impl $name for [u8; 5] {}
        impl $name for [u8; 6] {}
        impl $name for [u8; 7] {}
        impl $name for [u8; 8] {}
        impl $name for [u8; 9] {}
        trait $name {}
    ($name:ident) => {
    other_element::<[u16; 3]>();
    other_element::<[u32; 77]>();
    other_element::<[u32; N]>();
    other_element::<[u8; 11]>();
    other_element::<[u8; N]>();
    other_element::<[u8; THREE]>();
    };
// Copyright 2026 Anthropic PBC
// Each trait has enough impls for one head that the index tells them apart by a number.
// SPDX-License-Identifier: Apache-2.0
const THREE: usize = 1 + 2;
fn other_element<T: OtherElement>() {}
fn searches<const N: usize>() {
for_lengths!(Computed);
for_lengths!(Generic);
for_lengths!(OtherElement);
impl Computed for [u8; THREE] {}
impl Counted for Count<10> {}
impl Counted for Count<1> {}
impl Counted for Count<2> {}
impl Counted for Count<3> {}
impl Counted for Count<4> {}
impl Counted for Count<5> {}
impl Counted for Count<6> {}
impl Counted for Count<7> {}
impl Counted for Count<8> {}
impl Counted for Count<9> {}
impl Counted for Count<THREE> {}
impl Generic for [u16; 4] {}
impl OtherElement for [u16; 3] {}
impl<const N: usize> Generic for [u16; N] {}
impl<const N: usize> OtherElement for [u32; N] {}
macro_rules! for_lengths {
struct Count<const N: usize>;
trait Counted {}
}
}
