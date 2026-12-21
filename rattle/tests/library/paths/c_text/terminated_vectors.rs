// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use std::error::Error;
use std::ffi::{CString, FromVecWithNulError};

fn show(bytes: &[u8]) {
    match CString::from_vec_with_nul(bytes.to_vec()) {
        Ok(text) => println!("{text:?} {:?}", text.as_bytes_with_nul()),
        Err(error) => {
            println!("{error}");
            println!("  {error:?} {:?} {}", error.as_bytes(), error.source().is_none());
            println!("  {:?}", error.into_bytes());
        }
    }
}

fn refusal(bytes: &[u8]) -> FromVecWithNulError {
