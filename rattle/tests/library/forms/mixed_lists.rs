// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Lists whose elements are two forms of text.

use std::borrow::Cow;
use std::ffi::{CString, OsStr, OsString};
use std::path::{Path, PathBuf};

macro_rules! both_ways {
    ($left:expr, [$($right:expr),*]) => {
        $(print!("{}{} ", u8::from([$left] == [$right]), u8::from([$right] == [$left]));)*
        println!();
    };
}

fn compare(a: &str, b: &str) {
    let (text, system, path) = (String::from(b), OsString::from(b), PathBuf::from(b));
    let lent_text = || Cow::<str>::Borrowed(b);
    let lent_system = || Cow::<OsStr>::Borrowed(OsStr::new(b));
    let own_path = || Cow::<Path>::Owned(PathBuf::from(b));

    both_ways!(a, [text.clone(), &text, lent_text(), OsStr::new(b), system.clone(), &system]);
    both_ways!(String::from(a), [lent_text()]);
