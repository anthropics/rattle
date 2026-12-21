// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use std::ffi::{CString, OsStr};
use std::path::{Path, PathBuf};

fn main() {
    let (a, b) = (Path::new("a/b"), Path::new("a//c"));
    println!("{:?} {:?} {:?}", a.cmp(b), b.cmp(&a), a.partial_cmp(b));
    println!("{} {} {} {} {} {}", a.eq(b), a.ne(b), a.lt(b), a.le(a), a.gt(b), b.ge(a));
    let owned = PathBuf::from("a/./b");
