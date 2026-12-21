// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use std::sync::Arc;

trait Base {}

trait Both: Base {}

fn upcast<'a>(object: Arc<dyn Both + 'a>) -> Arc<dyn Base + 'static> {
    object
}

trait Lends<'a> {
    fn get(self: Arc<Self>) -> &'a u8;
}
