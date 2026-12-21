// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A future from another crate.

use std::future::Future;
use std::pin::Pin;
use std::task::{Context, Poll};

pub struct Timer {
    pub left: u32,
    pub name: String,
}

impl Future for Timer {
    type Output = usize;
