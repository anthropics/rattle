// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use std::error::Error;
use std::num::{ParseFloatError, ParseIntError};
use std::{fmt, io};

#[derive(Debug)]
enum Failure {
    Named(&'static str),
    Caused(Box<dyn Error>),
}

impl fmt::Display for Failure {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "failure")
    }
}

impl Error for Failure {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        match self {
            Failure::Named(_) => None,
            Failure::Caused(cause) => Some(cause.as_ref()),
        }
    }
}

#[derive(Debug)]
struct Wrap<T>(T);

impl<T> fmt::Display for Wrap<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "wrap")
    }
