// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The expected type picks what `as_ref` gives, even where the library has a usual choice.

use std::borrow::Cow;
use std::ffi::{OsStr, OsString};
use std::path::{Path, PathBuf};

struct Tag(usize);

impl AsRef<Tag> for String {
    fn as_ref(&self) -> &Tag {
        &Tag(7)
    }
}

fn depth(path: &Path) -> usize {
    path.components().count()
}

fn is_hidden<S: AsRef<OsStr>>(name: S) -> bool {
    name.as_ref().as_encoded_bytes().starts_with(b".")
}

fn system_text() {
    let (path, text) = (PathBuf::from(".a"), OsString::from("b"));
    assert!(is_hidden(".a") && is_hidden(String::from(".a")) && is_hidden(&path) && !is_hidden(&text));

    let (name, whole): (&OsStr, &Path) = (path.as_ref(), text.as_ref());
    assert!(name == ".a" && whole == Path::new("b"));
}

/// A sheet of a score. It has a view as the system's text, and none as a path.
enum Sheet {
    Cover,
    Part(OsString),
}

impl AsRef<OsStr> for Sheet {
    fn as_ref(&self) -> &OsStr {
        match self {
            Sheet::Cover => OsStr::new("cover.svg"),
            Sheet::Part(location) => location,
        }
    }
}

/// That view is all that these functions of paths ask for.
fn sheets() {
    let oboe = Sheet::Part(OsString::from("winds/oboe.2"));
    let lent = Path::new(&oboe);
    assert!(depth(lent) == 2 && lent.parent() == Some(Path::new("winds")));
