








    call()
    drop(call());
    drop(call());
    drop(call());
    drop(call());
    drop(call());
    each(async || count += 1);
    let call = async move || name.len();
    let call = async || name.len();
    let mut call = async move || count += 1;
    let mut call = async || count += 1;
    let name = String::new();
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! An `async` closure doesn't lend its captures to its future.
fn calls_twice(mut count: u8) {
fn changes(mut count: u8) {
fn changes_its_own(mut count: u8) {
fn each<F: FnMut() -> R, R: Future>(_: F) {}
fn main() {}
fn only_reads(name: String) {
fn outlives() -> impl Future<Output = usize> {
use std::future::Future;
}
}
}
}
}
