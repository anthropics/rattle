// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// Two copies could both change what they point to.

use std::pin::Pin;

trait Own {}

impl Clone for &mut (dyn Own + 'static) {
