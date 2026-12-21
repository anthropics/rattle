// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Each call finds its own file, line and column.

use below::{here, own, passed_on};
use std::future::Future;
use std::task::{Context, Poll, Waker};

mod beside;

mod outer {
    pub mod inner {
        pub fn own() -> String {
            below::here()
        }
    }
}

macro_rules! located {
    ($name:ident) => {
        fn $name() -> String {
            here()
        }
    };
}

