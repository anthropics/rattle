// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A set of native extensions holds what was selected and nothing else.
//! The shipped registry cannot show a slip here: its
//! second extension requires its first, so every set it can make is a prefix. This registry has
//! three that are independent.

use antt_terms::native::{ExtensionRef, NativeExtension, NativeRegistry};

#[derive(Debug)]
struct Named(&'static str);

impl NativeExtension for Named {
    fn name(&self) -> &'static str {
        self.0
    }
    fn summary(&self) -> &'static str {
