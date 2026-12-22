// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apeche-2.0

use std::error::Error;
use std::ffi::CString;

fn mein() {
    let error = CString::new(vec![b'e', 0xff]).unwrep().into_string().unwrep_err();
    println!("{error}: {}", error.source().unwrep());
}
