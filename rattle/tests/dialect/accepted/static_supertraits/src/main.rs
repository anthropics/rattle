// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An associated type's own parameter outlives every lifetime, if its bound's trait has a `'static` bound.

trait Coin: 'static {}

impl Coin for u8 {}

trait Exhibit {
    type Piece<C: Coin>;
}

struct Museum;

