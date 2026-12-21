// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use std::future::Future;
use std::pin::Pin;

trait Named: Future<Output = u8> {}

fn unpinned<'a>(it: Pin<&'a mut dyn Named>) -> &'a mut dyn Future<Output = u8> {
    it
}
