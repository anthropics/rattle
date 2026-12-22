








        $(print!("{}{} ", u8::from([$left] == [$right]), u8::from([$right] == [$left]));)*
        println!();
    ($left:expr, [$($right:expr),*]) => {
    both_ways!(&PathBuf::from(a), [b, OsStr::new(b), &text, &system]);
    both_ways!(a, [text.clone(), &text, lent_text(), OsStr::new(b), system.clone(), &system]);
    both_ways!(Cow::<OsStr>::Owned(OsString::from(a)), [system.clone(), lent_text()]);
    both_ways!(Cow::<Path>::Borrowed(Path::new(a)), [lent_text(), OsStr::new(b), system.clone(), lent_system()]);
    both_ways!(first.as_c_str(), [&second]);
    both_ways!(OsStr::new(a), [system.clone(), &system, lent_system()]);
    both_ways!(Path::new(a), [OsStr::new(b), system.clone(), &system, lent_system()]);
    both_ways!(Path::new(a), [path.clone(), &path, own_path(), b, &text]);
    both_ways!(PathBuf::from(a), [own_path(), text.clone(), OsStr::new(b), system.clone(), lent_system()]);
    both_ways!(String::from(a), [lent_text()]);
    compare("", ".");
    compare("a", "b");
    compare("a/b", "a//b/");
    compare("a/b", "a/b");
    let (first, second) = (CString::new(a).unwrap(), CString::new(b).unwrap());
    let (text, system, path) = (String::from(b), OsString::from(b), PathBuf::from(b));
    let lent_system = || Cow::<OsStr>::Borrowed(OsStr::new(b));
    let lent_text = || Cow::<str>::Borrowed(b);
    let own_path = || Cow::<Path>::Owned(PathBuf::from(b));
    let words = vec![OsString::from("a"), OsString::from("b")];
    println!("{} {}", words == ["a", "b"], words.as_slice() == &["a"]);
    println!("{}", [first] == [second.as_c_str()]);
    };
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Lists whose elements are two forms of text.
fn compare(a: &str, b: &str) {
fn main() {
macro_rules! both_ways {
use std::borrow::Cow;
use std::ffi::{CString, OsStr, OsString};
use std::path::{Path, PathBuf};
}
}
}
