// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A trait's method that a path names, for something with no size.

use std::error::Error;
use std::ffi::{CStr, OsStr};
use std::fmt::{self, Debug, Display};
use std::hash::{DefaultHasher, Hash, Hasher};
use std::path::Path;

struct Shown<'a>(&'a str, &'a [u8], &'a dyn Display, &'a Path);

impl Display for Shown<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        Display::fmt(self.0, f)?;
        <str as Debug>::fmt(self.0, f)?;
        Debug::fmt(self.1, f)?;
        <dyn Display as Display>::fmt(self.2, f)?;
        Debug::fmt(self.3, f)
    }
}

trait Gives<T> {
    fn give(&self) -> T;
    fn reset(&mut self);
}

trait Source: Gives<u8> {}

struct Five(u8);

impl Gives<u8> for Five {
    fn give(&self) -> u8 {
        self.0
    }

    fn reset(&mut self) {
        self.0 = 5;
    }
}

impl Source for Five {}

trait Which {
    fn which(&self) -> &'static str;
}

impl Which for str {
