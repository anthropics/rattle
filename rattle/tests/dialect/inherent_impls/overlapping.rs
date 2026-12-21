// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

pub struct Pair<A, B>(A, B);

impl<T> Pair<T, T> {
