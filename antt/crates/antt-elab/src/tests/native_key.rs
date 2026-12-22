














                "{}",
                r#"It reads only "name", "src", "mounts", "native-extensions", "axioms""#
                stopped.message.finding()
                stopped.message.finding().contains(why),
            "abbrev pub b : Type 1\nb = Type 0\n".to_string(),
            "app/antt-project.json",
            "app/src/Lib.antt",
            "base/antt-project.json",
            "base/src/Lib.antt",
            "from base use b\n\nabbrev pub a : Type 1\na = b\n".to_string(),
            "{why}"
            "{}",
            && note.contains(
            ),
            );
            ..CheckOptions::on(stack)
            .expect("a library of files")
            .join("Lib.antt");
            .src()
            assert!(
            Err(stopped.message.finding()),
            format!(r#"{at}names "two", which requires "one"; name it too"#)
            format!(r#"{{"name":"app","mounts":{{"base":"../base"}}{app_key}}}"#),
            format!(r#"{{"name":"base"{base_key}}}"#),
            let stopped = m.stopped.as_ref().expect("stopped");
            natives,
            natives_of(NativeSet::default(), Some(&project)).map(|_| ())
            r#"{"code":"native-extensions-of-the-project-refused","why":{"not_yet_data":"what-is-wrong-with-the-native-extensions-named"}}"#
            r#"{at}names "one", and this program has no native extension built in, so it cannot check this project"#
            r#"{at}names "three", and there is no native extension of that name; the available ones are one, two"#
            refused(host, r#"["two"]"#),
            stopped.message.finding()
            stopped.message.finding().contains(why),
            super::matter_session::matter_of(&stopped),
            why.contains(r#"/somewhere/antt-project.json: expected "native-extensions": [ extension names … ]"#),
            with(NativeSet::default()),
            with(NativeSet::none_of(registry())),
        "binds nothing"
        "{note}"
        (
        (
        (
        (
        )
        )
        ),
        ),
        ),
        ),
        );
        );
        );
        );
        );
        );
        // (the words are `natives_of`'s, and nothing more)
        // a file
        // a host's own module
        // a whole project; a library
        assert!(
        assert!(
        assert!(!all.session.modules.is_empty());
        assert!(all.session.modules.iter().all(|m| m.stopped.is_none()));
        assert!(checked.stopped.is_none());
        assert!(key.is_ok_and(|key| key.contains(r#"natives={"one"}"#)));
        assert!(refused.is_err_and(|e| e.to_string().contains(why)));
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(all.session.globals.natives().names(), ["one"]);
        assert_eq!(checked.globals.natives().names(), ["one"]);
        assert_eq!(library.globals.natives().names(), ["one"]);
        for m in &all.session.modules {
        format!(
        format!(
        format!(r#"{at}names "one" twice"#)
        let (has, has_not) = (
        let all = crate::session::check_project(&project, &order, has.clone()).expect("opens");
        let all = crate::session::check_project(&project, &order, has_not.clone()).expect("opens");
        let checked = crate::session::check_path(&path, &src, has.clone());
        let checked = crate::session::check_path(&path, &src, has_not.clone());
        let key = opened.map(|e| String::from_utf8_lossy(e.key_prefix()).into_owned());
        let library = crate::session::check_library(&project, 0, has.clone()).expect("opens");
        let mut resolve = crate::session::ProjectModules::new(project.clone(), 0);
        let mut resolve = crate::session::ProjectModules::new(project.clone(), 0);
        let opened = crate::session::entry::Entry::open("app.Made", &[], &mut resolve, has);
        let order = project.check_order();
        let path = dir.join(file);
        let path = project.libraries[0]
        let project = Project::read(&file).expect("read");
        let refused = crate::session::entry::Entry::open("app.Made", &[], &mut resolve, has_not);
        let src = std::fs::read_to_string(&path).expect("read");
        let stopped = checked.stopped.expect("stopped");
        let why = "has no native extension built in";
        let why = project(&format!(r#","native-extensions":{bad}"#)).expect_err(bad);
        let with = |natives| CheckOptions {
        natives_of(none, Some(&base)).map(|s| s.names()),
        note.contains(r#"the key "native-extension" (mistyped?)"#)
        Ok(vec!["one"])
        refused(NativeSet::default(), r#"["one"]"#),
        refused(none, r#"["one","one"]"#),
        refused(none, r#"["three"]"#),
        self.0
        self.1
        std::fs::create_dir_all(path.parent().expect("a folder")).expect("folders");
        std::fs::write(path, text).expect("written");
        }
        };
    );
    );
    );
    );
    );
    // (asked again of its own answer, it answers the same: a host and the session may both ask)
    // (it is a key that antt reads, and the note on one that it does not read lists it)
    // (one string is one name)
    // a host with no extension built in does not pass the key over
    // no project, no key, an empty list: the host's own
    // the file alone; both, with a name in both
    // the list is held by itself: what the host enabled does not complete it
    ] {
    antt_terms::with_large_stack(move |stack| {
    assert!(
    assert!(naming("[]").native_extensions.is_empty());
    assert!(project("").expect("no key").native_extensions.is_empty());
    assert!(refused(none, r#"[""]"#).contains(r#"names "", and there is no native"#));
    assert!(refused(none, r#"["one,two"]"#).contains(r#"names "one,two", and there is no native"#));
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(names(none, Some(&naming("[]"))), Ok(vec![]));
    assert_eq!(names(none, Some(&naming(r#"["one"]"#))), Ok(vec!["one"]));
    assert_eq!(names(one, None), Ok(vec!["one"]));
    assert_eq!(names(one, Some(&both)), Ok(vec!["one", "two"]));
    assert_eq!(names(one, Some(&project("").unwrap())), Ok(vec!["one"]));
    assert_eq!(natives_of(joined, Some(&both)), Ok(joined));
    assert_eq!(natives_of(none, Some(&app)).map(|s| s.names()), Ok(vec![]));
    assert_eq!(read.native_extensions, ["two", "one"]);
    assert_eq!(read.unread_note(), None);
    dir
    fn name(&self) -> &'static str {
    fn requires(&self) -> &'static [&'static str] {
    fn summary(&self) -> &'static str {
    for (file, text) in [
    for bad in [r#""one""#, "[1]", r#"{"one":true}"#, "null"] {
    for host in [none, one] {
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let app = Project::read(&dir.join("app/antt-project.json")).expect("read");
    let at = r#"/somewhere/antt-project.json: "native-extensions" "#;
    let base = Project::read(&dir.join("base/antt-project.json")).expect("read");
    let both = naming(r#"["two","one"]"#);
    let dir = on_disk("asks", KEY, "");
    let dir = on_disk("inherit", "", KEY);
    let dir = std::env::temp_dir().join(format!("antt-native-key-{tag}-{}", std::process::id()));
    let file = dir.join("app/antt-project.json");
    let joined = natives_of(one, Some(&both)).expect("joined");
    let names = |host, project: Option<&Project>| natives_of(host, project).map(|set| set.names());
    let none = NativeSet::none_of(registry());
    let none = NativeSet::none_of(registry());
    let none = NativeSet::none_of(registry());
    let note = note.unread_note().expect("a note");
    let note = project(r#","native-extension":["one"]"#).expect("a mistyped key");
    let one = registry().select("one").expect("one");
    let one = registry().select("one").expect("one");
    let read = naming(r#"["two","one"]"#);
    let refused = |host, names: &str| natives_of(host, Some(&naming(names))).expect_err(names);
    let text = format!(r#"{{"name":"p"{more}}}"#);
    NativeRegistry::new(&ALL)
    project(&format!(r#","native-extensions":{names}"#)).expect("a project file")
    Project::parse(std::path::Path::new("/somewhere/antt-project.json"), &text)
    }
    }
    }
    }
    }
    }
    });
#[derive(Debug)]
#[test]
#[test]
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! ([`natives_of`]), and that a session over a project asks for itself.
//! The project file's `"native-extensions"`: how it is read, how it joins what the host enabled
/// A project file with one library and, at its top, `more`.
/// An extension that binds nothing.
/// Every way of opening a session over a project enables what its file names, with no word from the host but its
/// registry; and a host that has no registry is refused by each.
/// The key is the checked project's own. What the file that governs a dependency's sources names is not asked.
/// Two projects on disk. `app`'s file lists `base`, whose sources `base`'s own file governs.
fn a_dependencys_key_is_not_inherited() {
fn a_list_that_cannot_be_had_is_refused_in_words() {
fn a_session_over_a_project_asks_for_itself() {
fn naming(names: &str) -> Project {
fn project(more: &str) -> Result<Project, String> {
fn registry() -> NativeRegistry {
fn the_files_extensions_join_the_hosts() {
fn the_key_is_read_as_written() {
impl NativeExtension for Ext {
pub(super) const KEY: &str = r#","native-extensions":["one"]"#;
pub(super) fn on_disk(tag: &str, app_key: &str, base_key: &str) -> std::path::PathBuf {
static ALL: [ExtensionRef; 2] = [&ONE, &TWO];
static ONE: Ext = Ext("one", &[]);
static TWO: Ext = Ext("two", &["one"]);
struct Ext(&'static str, &'static [&'static str]);
use antt_terms::native::{ExtensionRef, NativeExtension, NativeRegistry, NativeSet};
use crate::project::Project;
use crate::session::{CheckOptions, natives_of};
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
