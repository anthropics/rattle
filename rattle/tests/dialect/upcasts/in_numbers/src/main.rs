// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A length or a discriminant may have an upcast.

trait Shape {}

trait Square: Shape {}

impl Shape for u8 {}

impl Square for u8 {}

const SQUARE: &dyn Square = &1u8;

