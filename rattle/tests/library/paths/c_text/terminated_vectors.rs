





            println!("  {:?}", error.into_bytes());
            println!("  {error:?} {:?} {}", error.as_bytes(), error.source().is_none());
            println!("{error}");
        Err(error) => {
        Ok(text) => println!("{text:?} {:?}", text.as_bytes_with_nul()),
        }
    CString::from_vec_with_nul(bytes.to_vec()).unwrap_err()
    let error = refusal(b"oak");
    match CString::from_vec_with_nul(bytes.to_vec()) {
    println!("{} {}", error == error.clone(), error == refusal(b"elm"));
    show(b"");
    show(b"\0");
    show(b"\0\0");
    show(b"\xff\0");
    show(b"o\0k");
    show(b"o\0k\0");
    show(b"oak");
    show(b"oak\0");
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
fn main() {
fn refusal(bytes: &[u8]) -> FromVecWithNulError {
fn show(bytes: &[u8]) {
use std::error::Error;
use std::ffi::{CString, FromVecWithNulError};
}
}
}
