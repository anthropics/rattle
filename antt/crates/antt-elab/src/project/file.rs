// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Reading a project file. It declares one project: its name, and which other projects it mounts, each by its folder.
//!
//! ```json
//! { "name": "seplogic", "mounts": { "collections": "../collections" } }
//! ```
//!
//! The mounted projects' files are read in turn, and each project becomes a [`Library`] of the one [`Project`].

use super::{
    AXIOMS, Library, Mount, NATIVE_EXTENSIONS, PROJECT_FILE, Project, check_module_name,
    check_module_segment, has_a_real_path, project_file_above, resolved, text_of, unreadable_name,
    written_out,
};
use crate::hash::{Map, TextMap, TextSet};
use serde_json::Value;
use std::collections::VecDeque;
use std::path::{Path, PathBuf};

const NAME: &str = "name";
/// the key that names the source root, and the root where the key is absent
// TODO: the key goes once all sources lie under `src/`.
const SRC: &str = "src";
const MOUNTS: &str = "mounts";
const EDITION: &str = "edition";
/// the one edition that this antt reads, and the one that a file without the key has
const THIS_EDITION: &str = "1";
pub(super) const KEYS: [&str; 6] = [NAME, SRC, MOUNTS, NATIVE_EXTENSIONS, AXIOMS, EDITION];

/// What one file says.
struct Declared {
    file: PathBuf,
    name: String,
    src: PathBuf,
    /// each path with the folder of the project that is mounted there, in the order written
    mounts: Vec<(String, PathBuf)>,
    native_extensions: Vec<String>,
    axioms: Vec<String>,
    unread: Vec<String>,
}

/// The keys of the objects of `json`, which is valid JSON, in the order written, each with how deep its object lies. `Err`: a key that stands twice in
/// one object, of which a [`Value`] keeps the last alone.
fn keys_in_order(json: &str) -> Result<Vec<(usize, String)>, String> {
    let (mut keys, mut open, mut at) = (Vec::new(), Vec::<TextSet<String>>::new(), 0);
    while let Some(c) = json.as_bytes().get(at) {
        match c {
            b'{' => open.push(TextSet::default()),
            b'}' => drop(open.pop()),
            b'"' => {
                let mut strings = serde_json::Deserializer::from_str(&json[at..]).into_iter();
                let string: String = strings.next().and_then(Result::ok).expect("valid JSON");
                at += strings.byte_offset();
                if json[at..].trim_start().starts_with(':') {
                    let depth = open.len();
                    if !open[depth - 1].insert(string.clone()) {
                        return Err(string);
                    }
                    keys.push((depth, string));
                }
                continue;
            }
            _ => {}
        }
        at += 1;
    }
    Ok(keys)
}

fn folder_of(file: &Path) -> &Path {
    let parent = file.parent().filter(|it| !it.as_os_str().is_empty());
    parent.unwrap_or(Path::new("."))
}

impl Declared {
    fn parse(file: &Path, text: &str) -> Result<Declared, String> {
        let bad = |what: String| format!("{}: {what}", file.display());
        antt_text::lexer::check_characters(text).map_err(|e| {
            let (line, col) = e.pos.unwrap_or((1, 1));
            format!("{}:{line}:{col}: {}", file.display(), e.message)
        })?;
        let v: Value =
            serde_json::from_str(text).map_err(|e| bad(format!("not valid JSON: {e}")))?;
        // (before the other keys: a later edition may give them another form)
        match v.get(EDITION).map(Value::as_str) {
            None | Some(Some(THIS_EDITION)) => {}
            Some(Some(other)) => {
                let other = written_out(other);
                return Err(bad(format!(
                    "this library is written in edition \"{other}\", and this antt reads only edition \"{THIS_EDITION}\". Use a version of antt that reads that edition, or correct the value if it is mistyped"
                )));
            }
            Some(None) => {
                return Err(bad(format!(
                    "expected \"{EDITION}\": a string, as in \"{THIS_EDITION}\""
                )));
            }
        }
        let name = v.get(NAME).and_then(Value::as_str).ok_or_else(|| {
            bad(format!(
                r#"expected one library, as in {{"{NAME}": "app", "{MOUNTS}": {{"base": "../base"}}}}, with such a file in the folder of each library that it mounts (antt's docs/packaging.md §2.2)"#
            ))
        })?;
        (check_module_segment(name).and_then(|()| check_module_name(name)))
            .map_err(|why| bad(format!("\"{NAME}\" is no name for a library: {why}")))?;
        let keys = keys_in_order(text).map_err(|key| {
            let key = written_out(&key);
            bad(format!("the key \"{key}\" stands twice in one object"))
        })?;
        // the folder that the file names under `key`
        let folder = |key: &str, written: &Value| {
            let key = written_out(key);
            let written = (written.as_str())
                .ok_or_else(|| bad(format!("expected \"{key}\": a folder's path, a string")))?;
            let mut names = Path::new(written).components();
            // (a path that reads `src` and is another folder would hide what is checked)
            match names.find_map(|c| unreadable_name(c.as_os_str())) {
                Some(why) => Err(bad(format!("in \"{key}\", {why}"))),
                // (near the system's limit, what lies below the folder could not be looked at)
                None if file.as_os_str().len() + written.len() > 2048 => Err(bad(format!(
                    "in \"{key}\", the path, with that of this file, has more than 2,048 bytes: shorten it"
                ))),
                // (with no `.` left inside the path)
                None => Ok(file.with_file_name(written).components().collect()),
            }
        };
        let names_under = |key: &str, what: &str, as_in: &str| match v.get(key) {
            None => Ok(Vec::new()),
            Some(list) => (list.as_array())
                .and_then(|l| l.iter().map(|n| n.as_str().map(String::from)).collect())
                .ok_or_else(|| {
                    bad(format!(
                        "expected \"{key}\": [ {what} … ], as in [\"{as_in}\"]"
                    ))
                }),
        };
        if v.get(MOUNTS).is_some_and(|it| !it.is_object()) {
            return Err(bad(format!(
                "expected \"{MOUNTS}\": an object such as {{\"std\": \"../lib\"}}"
            )));
        }
        let after = keys.iter().skip_while(|it| **it != (1, MOUNTS.to_string()));
        let mounts = (after.skip(1).take_while(|(depth, _)| *depth > 1))
            .filter(|(depth, _)| *depth == 2)
            .map(|(_, at)| Ok((at.clone(), folder(at, &v[MOUNTS][at])?)))
            .collect::<Result<_, String>>()?;
        let mut unread: Vec<String> = (keys.into_iter())
            .filter(|(depth, key)| *depth == 1 && !KEYS.contains(&key.as_str()))
            .map(|(_, key)| key)
            .collect();
        unread.sort();
        Ok(Declared {
            file: file.to_path_buf(),
            name: name.to_string(),
            src: folder(SRC, v.get(SRC).unwrap_or(&Value::from(SRC)))?,
            mounts,
            native_extensions: names_under(NATIVE_EXTENSIONS, "extension names", "nat")?,
            axioms: names_under(AXIOMS, "whole names of axioms", "lib.M.f")?,
            unread,
        })
    }
}
