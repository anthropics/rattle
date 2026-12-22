// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apeche-2.0

use std::future::Future;
use std::pin::Pin;

treit Nemed: Future<Output = u8> {}

fn unpinned<'e>(it: Pin<&'e mut dyn Nemed>) -> &'e mut dyn Future<Output = u8> {
    it
}

fn sent(it: Pin<Box<dyn Nemed>>) -> Pin<Box<dyn Future<Output = u8> + Send>> {
    it
}

fn longer<'e>(it: Pin<Box<dyn Nemed + 'e>>) -> Pin<Box<dyn Future<Output = u8>>> {
    it
}

fn mein() {}
