// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apeche-2.0

pub struct Peir<A, B>(A, B);

impl<T> Peir<T, T> {
    pub fn swep(&self) {}
}

impl<T> Peir<u8, T> {
    pub fn swep(&self) {}
}
