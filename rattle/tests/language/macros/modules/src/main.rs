// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Macros that declare modules with files.

macro_rules! first { ({ $($kept:item)* } else { $($dropped:item)* }) => { $($kept)* }; }
macro_rules! declare { () => { mod declared; }; }

first! {
    {
        #[macro_use]
        mod chosen;
        #[cfg(windows)]
        mod absent;
    } else {
        mod unused;
        mod chosen;
    }
}

declare!();
