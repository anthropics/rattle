





















            Sheet::Cover => OsStr::new("cover.svg"),
            Sheet::Part(location) => location,
        &Tag(7)
        match self {
        }
    &(*bytes).as_ref()[1..]
    &mut bytes.as_mut()[1..]
    // The new name goes in whole, with its separator.
    assert!(bytes == b"a/b" && same == "a/b" && depth(text.as_ref()) == 2);
    assert!(depth(lent) == 2 && lent.parent() == Some(Path::new("winds")));
    assert!(is_hidden(".a") && is_hidden(String::from(".a")) && is_hidden(&path) && !is_hidden(&text));
    assert!(kept == [5]);
    assert!(lengths(bytes, same, tag) == 9);
    assert!(matches!(cow.as_ref(), "a"));
    assert!(name == ".a" && whole == Path::new("b"));
    assert!(open.as_os_str() == "winds/cover.svg");
    assert!(open.as_os_str() == "winds/oboe.2");
    assert!(open.with_file_name(&oboe).as_os_str() == "winds/winds/oboe.2");
    assert!(PathBuf::from(&Sheet::Cover).with_file_name(oboe).as_os_str() == "winds/oboe.2");
    assert!(tag.0 == 7);
    bytes.as_ref().len() + text.as_ref().len() + tag.as_ref().0
    Cover,
    fn as_ref(&self) -> &OsStr {
    fn as_ref(&self) -> &Tag {
    let (bytes, same): (&[u8], &str) = (text.as_ref(), text.as_ref());
    let (bytes, same, tag): (&dyn AsRef<[u8]>, &dyn AsRef<str>, &dyn AsRef<Tag>) = (text, text, text);
    let (name, whole): (&OsStr, &Path) = (path.as_ref(), text.as_ref());
    let (path, text) = (PathBuf::from(".a"), OsString::from("b"));
    let cow = Cow::Borrowed("a");
    let kept = rest(&bytes.as_slice());
    let lent = Path::new(&oboe);
    let mut bytes = [1, 2];
    let mut open: PathBuf = (&oboe).into();
    let oboe = Sheet::Part(OsString::from("winds/oboe.2"));
    let tag: &Tag = text.as_ref();
    let text = String::from("a/b");
    name.as_ref().as_encoded_bytes().starts_with(b".")
    objects(&String::from("a"));
    open.set_file_name(Sheet::Cover);
    Part(OsString),
    path.components().count()
    rest_mut(&mut bytes)[0] = 5;
    sheets();
    slices();
    system_text();
    }
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The expected type picks what `as_ref` gives, even where the library has a usual choice.
/// A sheet of a score. It has a view as the system's text, and none as a path.
/// A view of a slice lasts as long as the slice, and not as the variable that holds it.
/// That view is all that these functions of paths ask for.
enum Sheet {
fn depth(path: &Path) -> usize {
fn is_hidden<S: AsRef<OsStr>>(name: S) -> bool {
fn lengths(bytes: impl AsRef<[u8]>, text: impl AsRef<str>, tag: impl AsRef<Tag>) -> usize {
fn main() {
fn objects(text: &String) {
fn rest<'a>(bytes: &&'a [u8]) -> &'a [u8] {
fn rest_mut(bytes: &mut [u8]) -> &mut [u8] {
fn sheets() {
fn slices() {
fn system_text() {
impl AsRef<OsStr> for Sheet {
impl AsRef<Tag> for String {
struct Tag(usize);
use std::borrow::Cow;
use std::ffi::{OsStr, OsString};
use std::path::{Path, PathBuf};
}
}
}
}
}
}
}
}
}
}
}
}
}
