// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The project file's `"native-extensions"`: how it is read, how it joins what the host enabled
//! ([`natives_of`]), and that a session over a project asks for itself.

use crate::project::Project;
use crate::session::{CheckOptions, natives_of};
use antt_terms::native::{ExtensionRef, NativeExtension, NativeRegistry, NativeSet};

/// An extension that binds nothing.
#[derive(Debug)]
struct Ext(&'static str, &'static [&'static str]);

impl NativeExtension for Ext {
    fn name(&self) -> &'static str {
        self.0
    }
    fn requires(&self) -> &'static [&'static str] {
        self.1
    }
    fn summary(&self) -> &'static str {
        "binds nothing"
    }
}

static ONE: Ext = Ext("one", &[]);
static TWO: Ext = Ext("two", &["one"]);
static ALL: [ExtensionRef; 2] = [&ONE, &TWO];

fn registry() -> NativeRegistry {
    NativeRegistry::new(&ALL)
}

/// A project file with one library and, at its top, `more`.
fn project(more: &str) -> Result<Project, String> {
    let text = format!(r#"{{"name":"p"{more}}}"#);
    Project::parse(std::path::Path::new("/somewhere/antt-project.json"), &text)
}

fn naming(names: &str) -> Project {
    project(&format!(r#","native-extensions":{names}"#)).expect("a project file")
}

#[test]
fn the_key_is_read_as_written() {
    assert!(project("").expect("no key").native_extensions.is_empty());
    assert!(naming("[]").native_extensions.is_empty());
    let read = naming(r#"["two","one"]"#);
    assert_eq!(read.native_extensions, ["two", "one"]);
    // (it is a key that antt reads, and the note on one that it does not read lists it)
    assert_eq!(read.unread_note(), None);
    let note = project(r#","native-extension":["one"]"#).expect("a mistyped key");
    let note = note.unread_note().expect("a note");
    assert!(
        note.contains(r#"the key "native-extension" (mistyped?)"#)
            && note.contains(
                r#"It reads only "name", "src", "mounts", "native-extensions", "axioms""#
            ),
        "{note}"
    );
    for bad in [r#""one""#, "[1]", r#"{"one":true}"#, "null"] {
        let why = project(&format!(r#","native-extensions":{bad}"#)).expect_err(bad);
        assert!(
            why.contains(r#"/somewhere/antt-project.json: expected "native-extensions": [ extension names … ]"#),
            "{why}"
        );
    }
}

#[test]
fn the_files_extensions_join_the_hosts() {
    let none = NativeSet::none_of(registry());
    let one = registry().select("one").expect("one");
    let names = |host, project: Option<&Project>| natives_of(host, project).map(|set| set.names());
    // no project, no key, an empty list: the host's own
    assert_eq!(names(one, None), Ok(vec!["one"]));
    assert_eq!(names(one, Some(&project("").unwrap())), Ok(vec!["one"]));
    assert_eq!(names(none, Some(&naming("[]"))), Ok(vec![]));
    // the file alone; both, with a name in both
    assert_eq!(names(none, Some(&naming(r#"["one"]"#))), Ok(vec!["one"]));
    let both = naming(r#"["two","one"]"#);
    assert_eq!(names(one, Some(&both)), Ok(vec!["one", "two"]));
    // (asked again of its own answer, it answers the same: a host and the session may both ask)
    let joined = natives_of(one, Some(&both)).expect("joined");
    assert_eq!(natives_of(joined, Some(&both)), Ok(joined));
}

#[test]
fn a_list_that_cannot_be_had_is_refused_in_words() {
    let none = NativeSet::none_of(registry());
    let refused = |host, names: &str| natives_of(host, Some(&naming(names))).expect_err(names);
    let at = r#"/somewhere/antt-project.json: "native-extensions" "#;
    assert_eq!(
        refused(none, r#"["three"]"#),
        format!(
            r#"{at}names "three", and there is no native extension of that name; the available ones are one, two"#
        )
    );
    // (one string is one name)
    assert!(refused(none, r#"["one,two"]"#).contains(r#"names "one,two", and there is no native"#));
    assert!(refused(none, r#"[""]"#).contains(r#"names "", and there is no native"#));
    assert_eq!(
        refused(none, r#"["one","one"]"#),
        format!(r#"{at}names "one" twice"#)
    );
    // the list is held by itself: what the host enabled does not complete it
    let one = registry().select("one").expect("one");
    for host in [none, one] {
        assert_eq!(
            refused(host, r#"["two"]"#),
            format!(r#"{at}names "two", which requires "one"; name it too"#)
        );
    }
    // a host with no extension built in does not pass the key over
    assert_eq!(
        refused(NativeSet::default(), r#"["one"]"#),
        format!(
            r#"{at}names "one", and this program has no native extension built in, so it cannot check this project"#
        )
