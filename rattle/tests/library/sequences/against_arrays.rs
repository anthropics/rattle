// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

struct Meters(u8);

impl PartialEq<u8> for Meters {
    fn eq(&self, other: &u8) -> bool {
        self.0 == *other
    }
}

/// The bound needs an impl, where a bare `==` would coerce the array to a slice.
fn answers<A: PartialEq<B>, B>(left: A, right: B) -> (bool, bool) {
    (left == right, left != right)
}

fn compare<T: PartialEq<U>, U, const N: usize>(vector: Vec<T>, array: &[U; N]) {
    let of_slice = answers::<&[T], &[U; N]>(&vector, array);
