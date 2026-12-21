// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A function reads an argument through the trait that its bound names.

use std::env;
use std::ffi::{OsStr, OsString};
use std::path::{Path, PathBuf};

/// A kiln names one of two borrowed racks by its heat, and its path is the folder of that rack.
struct Kiln<'a> {
    degrees: u32,
    racks: &'a [&'a str; 2],
}

impl AsRef<OsStr> for Kiln<'_> {
    fn as_ref(&self) -> &OsStr {
        OsStr::new(self.racks[usize::from(self.degrees >= 600)])
    }
}

impl AsRef<Path> for Kiln<'_> {
    fn as_ref(&self) -> &Path {
        let rack = Path::new(self);
        rack.parent().unwrap_or(rack)
    }
}

/// Its text and its path differ.
struct Split;

impl AsRef<OsStr> for Split {
    fn as_ref(&self) -> &OsStr {
        OsStr::new("text")
    }
}

impl AsRef<Path> for Split {
    fn as_ref(&self) -> &Path {
        Path::new("elsewhere")
