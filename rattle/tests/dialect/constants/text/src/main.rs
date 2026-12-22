












        "" => 1,
        "long" => 4,
        _ => 5,
        it if it == "g" => 2,
        ONE => 3,
    (&["p", "q"], &Some("o"), &"r")
    *place = "n";
    is_send("s");
    is_send(kept());
    let captured = move || (*place, "c");
    let place: &mut &str = &mut "m";
    let text = "w";
    match text {
    pause().await;
    println!("{:?} {:?} {}", "".as_bytes(), (&"a", &&"b"), "é\0\u{10ffff}".len());
    println!("{:?} {}", captured(), OWN.with(|it| *it));
    println!("{:?}", ["", "g", "a", "long", "lone"].map(matched));
    println!("{ONE} {TWO} {PAIR:?} {LIST:?} {FOR_C:?} {LENGTH}");
    println!("{} {:?}", Sized([0; 2]).0.len(), promoted());
    println!("{} {} {}", "".as_ptr().is_null(), "ab".as_bytes()[1], *"x" == *"x");
    static OWN: &'static str = "t";
    text
    text.len()
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! String literals, wherever one may stand.
async fn kept() -> &'static str {
async fn pause() {}
const fn len(text: &str) -> usize {
const FOR_C: &CStr = c"e";
const LENGTH: usize = len("four");
const LIST: &[&str] = &["d", "dd"];
const ONE: &str = "a";
fn is_send<T: Send + 'static>(_value: T) {}
fn main() {
fn matched(text: &str) -> u8 {
fn promoted() -> (&'static [&'static str], &'static Option<&'static str>, &'static &'static str) {
static PAIR: [&str; 2] = ["c", ""];
static TWO: &str = "bb";
struct Sized([u8; len("xy")]);
thread_local! {
use std::ffi::CStr;
}
}
}
}
}
}
