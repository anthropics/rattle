// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use std::borrow::{Borrow, Cow};
use std::ffi::{CStr, CString};

fn show(text: Cow<'_, CStr>) {
    let is_borrowed = matches!(text, Cow::Borrowed(_));
    println!("{is_borrowed} {text:?} {:?} {}", text.to_bytes_with_nul(), &*text == c"oak");
    println!("  {:?} {:?}", text.clone().into_owned(), CString::from(text));
}

fn main() {
    let elm = CString::from(c"elm");
    let lent: &CStr = elm.borrow();
