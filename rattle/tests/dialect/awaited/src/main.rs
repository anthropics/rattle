// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `await` makes a future of what isn't one.

use std::future::{Future, IntoFuture, Ready, ready};
use std::task::{Context, Poll, Waker};

struct Request {
    retries: u32,
}

impl IntoFuture for Request {
    type Output = u32;
    type IntoFuture = Ready<u32>;

    fn into_future(self) -> Ready<u32> {
        ready(self.retries + 1)
    }
}

impl IntoFuture for &Request {
    type Output = u32;
    type IntoFuture = Ready<u32>;

