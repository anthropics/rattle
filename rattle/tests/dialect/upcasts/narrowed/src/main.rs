// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Upcasts of the library's traits, and of a generic one, all have generated proofs.

use std::error::Error;
use std::fmt::Debug;
use std::fmt::Display;
use std::io::BufRead;
use std::io::Read;
use std::io::Write;

fn shed(e: Box<dyn Error + Send + Sync>) -> Box<dyn Error> {
    e
}

fn shown(e: &dyn Error) -> &dyn Display {
    e
}

fn reader<'a>(r: &'a mut dyn BufRead) -> &'a mut dyn Read {
    r
}

fn writer(w: Box<dyn Write + Send>) -> Box<dyn Write> {
    w
}

fn job(f: Box<dyn Fn(u8) -> u8 + Send>) -> Box<dyn Fn(u8) -> u8> {
    f
}

fn items<T>(i: Box<dyn Iterator<Item = T> + Send>) -> Box<dyn Iterator<Item = T>> {
    i
}

trait Named: Debug {
    fn name(&self) -> &str;
