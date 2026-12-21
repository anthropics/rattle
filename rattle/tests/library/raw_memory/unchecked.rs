









        let bytes = &block.0[start..end];
        println!("{:?} {:?} {:?}", lengths::<u8, u64>(bytes), lengths::<u8, [u16; 3]>(bytes), lengths::<u8, ()>(bytes));
    (before.len(), middle.len(), after.len())
    (before[1], middle[1], after[0]) = (100, 0, 101);
    aligned();
    for (start, end) in [(0, 0), (0, 40), (1, 3), (1, 8), (3, 29), (8, 15)] {
    let (before, middle, after) = unsafe { block.0[2..14].align_to_mut::<u32>() };
    let (before, middle, after) = unsafe { elements.align_to::<U>() };
    let (front, rest) = unsafe { numbers.split_at_mut_unchecked(1) };
    let mut block = Aligned(std::array::from_fn(|index| index as u8));
    let mut numbers = [1, 2, 3];
    let mut text = String::from("ab");
    let triples = block.0[1..].as_chunks::<3>().0;
    println!("{:?} {:?}", lengths::<[u8; 3], u32>(triples), lengths::<[u8; 3], u8>(triples));
    println!("{:?} {:x?}", lengths::<(), u8>(&[(); 3]), unsafe { block.0[3..11].align_to::<u32>() });
    println!("{:?}", &block.0[..16]);
    println!("{:?}", unsafe { numbers.split_at_unchecked(2) });
    println!("{text} {:?}", unsafe { CString::from_vec_unchecked(b"name".to_vec()) }.as_bytes_with_nul());
    println!("{}", unsafe { Err::<u8, char>('e').unwrap_err_unchecked() });
    rest[1] += front[0];
    unsafe { text.as_mut_vec() }.extend("é".bytes());
    }
#[repr(align(16))]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Unsafe views of slices and strings.
fn aligned() {
fn lengths<T, U>(elements: &[T]) -> (usize, usize, usize) {
fn main() {
struct Aligned([u8; 40]);
use std::ffi::CString;
}
}
}
