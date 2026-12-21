// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A module that leaves itself out takes its outer attributes with it.

macro_rules! value { () => { 1 }; }

#[path = "missing"]
#[macro_use]
mod gone {
    #![cfg(windows)]

    pub mod inner;
}

