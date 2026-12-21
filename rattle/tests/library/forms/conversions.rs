// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Conversions and comparisons of a `Cow`, a pinned box and a shared error.

use std::borrow::Cow;
use std::error::Error;
use std::fmt;
use std::rc::Rc;
use std::sync::Arc;

fn described(error: impl Error) -> String {
    format!("{error} {:?}", error.source())
}
