









    assert!([0u8; <Option<u16>>::BYTES].len() == 2);
    assert!(matches!(3, u16::VERSION));
    assert!(sum::<u16>() == 22 && sum::<Option<u16>>() == 23);
    assert!(version(&Revised::<5>) == 5 && version(&hidden()) == 7);
    const BOUNDS: [u8; 2] = [0, 1 << 4];
    const BYTES: usize = 0;
    const BYTES: usize = 1 + 1;
    const BYTES: usize = T::BYTES;
    const BYTES: usize;
    const UNIT: &'static str = "byte";
    const UNIT: &'static str = "octet";
    const VERSION: u8 = 3;
    const VERSION: u8 = N;
    Revised::<7>
    T::BYTES + T::BOUNDS[1] as usize + T::UNIT.len()
    T::VERSION
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A trait's constants, which are methods here.
fn hidden() -> impl Packed {
fn sum<T: Packed>() -> usize {
fn version<T: Packed>(_: &T) -> u8 {
impl Packed for u16 {
impl<const N: u8> Packed for Revised<N> {
impl<T: Packed> Packed for Option<T> {
pub fn check() {
struct Revised<const N: u8>;
trait Packed {
}
}
}
}
}
}
}
}
