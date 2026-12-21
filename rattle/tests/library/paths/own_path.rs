// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A program's own type can be passed as a path.

use std::path::{Path, PathBuf};

struct Place(&'static str);

impl AsRef<Path> for Place {
    fn as_ref(&self) -> &Path {
        Path::new(self.0)
    }
