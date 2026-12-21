




    *changed.to_mut() = CString::from(c"oak");
    let elm = CString::from(c"elm");
    let is_borrowed = matches!(text, Cow::Borrowed(_));
    let lent: &CStr = elm.borrow();
    let mut changed: Cow<'_, CStr> = Cow::from(&elm);
    println!("  {:?} {:?}", text.clone().into_owned(), CString::from(text));
    println!("{:?}", changed.to_mut());
    println!("{elm:?}");
    println!("{is_borrowed} {text:?} {:?} {}", text.to_bytes_with_nul(), &*text == c"oak");
    println!("{lent:?} {}", Cow::from(&elm).as_ptr() == elm.as_ptr());
    show(changed);
    show(Cow::default());
    show(Cow::from(&elm));
    show(Cow::from(c""));
    show(Cow::from(c"oak"));
    show(Cow::from(elm.clone()));
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
fn main() {
fn show(text: Cow<'_, CStr>) {
use std::borrow::{Borrow, Cow};
use std::ffi::{CStr, CString};
}
}
