// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a command does where standard output or standard error cannot be written. It does not panic.
//!
//! Standard output: a reader that has gone away (`antt check … | head`) has what it wanted, and the command ends with the exit status that it would have had. Any other failure (a full
//! disk) is said in one line on standard error, and the exit status is 2, as `antt report`'s and `antt print`'s is: whoever reads the output has only part of it, so the command's own
//! status would mislead.
//!
//! Standard error: a failure can be said nowhere and decides nothing. The command goes on, writes on standard output what it would have written, and ends as it would have.

mod common;

use std::process::{Command, Stdio};

/// Where a stream of the command goes, if not to a pipe that is read to its end.
#[derive(Clone, Copy, Debug)]
enum To {
    /// a pipe whose reader has gone before the first byte
    NoReader,
    /// a device with no room
    NoRoom,
}

impl To {
    fn stdio(self) -> Stdio {
        match self {
            To::NoReader => {
                let (reader, writer) = std::io::pipe().expect("a pipe");
                drop(reader);
                writer.into()
            }
            To::NoRoom => {
                let full = std::fs::OpenOptions::new().write(true).open("/dev/full");
                full.expect("/dev/full").into()
            }
        }
    }
}

/// How `command` ended, and what it wrote on each stream that is read.
fn ended(command: &mut Command) -> (Option<i32>, String, String) {
    let out = command.output().expect("it runs");
    (
        out.status.code(),
        String::from_utf8_lossy(&out.stdout).into_owned(),
        String::from_utf8_lossy(&out.stderr).into_owned(),
    )
}

/// A project with a hole, a refused text and a text in order; a file that `antt fmt` would lay out otherwise; and a cache that a check of the project has filled. (The refused text leaves a
/// source-only mark there, and no checked file in part, since a whole path stands behind the name that the scope check refuses.)
struct Laid {
    dir: std::path::PathBuf,
}

impl Laid {
    fn new(tag: &str) -> Laid {
        let dir = option_env!("CARGO_TARGET_TMPDIR")
            .map_or_else(std::env::temp_dir, std::path::PathBuf::from)
            .join(format!("antt-streams-{tag}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(dir.join("src")).expect("a directory");
        let project = r#"{"name": "l"}"#;
        common::write(dir.join("antt-project.json"), project).expect("a file");
        for (file, text) in [
            ("src/Hole.antt", "abbrev pub x : Type 1\nx = ?\n"),
            (
                "src/Wrong.antt",
                "abbrev pub x : Type 1\nx = nowhere l.Good.x\n",
            ),
            ("src/Good.antt", "abbrev pub x : Type 1\nx = Type 0\n"),
            ("Loose.antt", "abbrev pub x   : Type 1\nx = Type 0\n"),
        ] {
            common::write(dir.join(file), text).expect("a file");
        }
        let laid = Laid { dir };
        ended(&mut laid.antt(&["check", "-j", "1", "."]));
        ended(&mut laid.antt(&["check", "src/Good.antt"]));
        laid
    }

    /// `antt ARGS` in the project's folder, over its cache.
    fn antt<S: AsRef<std::ffi::OsStr>>(&self, args: &[S]) -> Command {
        let mut command = Command::new(common::antt_program());
        (command.current_dir(&self.dir).args(args)).env("ANTT_CACHE_DIR", self.dir.join("cache"));
        command
    }

    /// A file of the cache whose first line begins so, and which is a record pack or is none.
    fn cached(&self, begins: &str, pack: bool) -> String {
        let mut folders = vec![self.dir.join("cache")];
        while let Some(folder) = folders.pop() {
            for entry in std::fs::read_dir(&folder).expect("a folder").flatten() {
                let path = entry.path();
                if path.is_dir() {
                    folders.push(path);
                } else if path.to_string_lossy().ends_with(".oantt")
                    && path.to_string_lossy().ends_with(".decls.oantt") == pack
                    && std::fs::read(&path).is_ok_and(|bytes| bytes.starts_with(begins.as_bytes()))
                {
                    return path.to_string_lossy().into_owned();
                }
            }
        }
        panic!("the cache has no file that begins {begins:?}")
    }

    /// The commands: the roads on which `crates/antt-cli/src/lib.rs` prints, but for `antt print --json` and `antt lsp`, which have tests of their own below.
    fn commands(&self) -> Vec<Vec<String>> {
        let core = concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../../fixtures/accept/core/Church.core.antt"
        );
        let (artifact, pack, marker) = (
            self.cached("--@ antt-checked ", false),
            self.cached("--@ antt-records ", true),
            self.cached("--@ antt-source-only", false),
        );
        let commands: [&[&str]; 28] = [
            &["check", "--no-cache", "src/Hole.antt"],
            &["check", "--no-cache", "--allow-holes", "src/Hole.antt"],
            &["check", "--no-cache", "src/Wrong.antt"],
            &["check", "--no-cache", "src/Good.antt"],
            &["check", "--no-cache", "-j", "1", "."],
            &["check", "--no-cache", "--allow-holes", "-j", "1", "."],
            &["nf", "--no-cache", "src/Good.antt", "x"],
            &["type", "--no-cache", "src/Good.antt", "x"],
            &["print", "--no-cache", "src/Good.antt"],
            &["report", "--no-cache", "src/Wrong.antt"],
            &["report", "--no-cache", "-j", "1", "."],
            &["tokens", "--no-cache", "src/Good.antt"],
            &["info", "--no-cache", "src/Good.antt"],
            &["info", "--no-cache", "src/Good.antt:1:12"],
            &["info", "--no-cache", "--json", "src/Good.antt:1:12"],
            &["info", "--no-cache", "src/Good.antt:1:12-1:13"],
            &["fmt", "--stdout", "Loose.antt"],
            &["fmt", "--check", "Loose.antt"],
            &["help"],
            &["check", "--help"],
            &["nowhere"],
            &["check", "-j", "1", core],
            &["check", "-j", "1", "--timings", core],
            &["nf", "-j", "1", core, "ten"],
            &["type", "-j", "1", core, "ten"],
            &["print", &artifact],
            &["print", &pack],
            &["print", &marker],
        ];
        (commands.iter())
            .map(|args| args.iter().map(|a| a.to_string()).collect())
            .collect()
    }
}

impl Drop for Laid {
    fn drop(&mut self) {
