






















            "{error:?}"
            error.message().contains("one state of the sources"),
            return Ok(report.interface().to_vec());
        );
        // An empty interface would say that the check linked a build.
        assert!(
        assert!(!self.check(project, "checked").unwrap().is_empty());
        assert!(build.0.join("checked").join(file).is_file(), "{file}");
        assert!(outcome.unwrap_err().contains("`Logic.A` has changed"));
        below.iter().for_each(|it| project.add_interface(it));
        Build(root)
        build.check(project, cache).map_err(|it| it.message().to_string())
        Err(report.error(0))
        files.add("Lib.antt", text, NO_LOCATION);
        if report.is_accepted() {
        let (mut path, mut files) = (Path::default(), Files::default());
        let mut project = Project::default();
        let mut project = Project::default();
        let mut project = Project::default();
        let name = format!("antt-facade-{}-{test}", std::process::id());
        let report = antt_facade::check(project, &self.folder(cache), 2);
        let root = std::env::temp_dir().join(name);
        let text = format!("from Prim.Native.Nat use ℕ\nabbrev pub limit : ℕ\nlimit = {limit}\n");
        path.push(library);
        project.add_cache(&self.folder("checked"));
        project.add_files(&path, files);
        project.add_folder("Logic", &build.folder("src"));
        project.add_folder("Logic", &self.folder("src"));
        project.add_folder("Logic", &self.folder("src"));
        project.check_whole("Logic");
        project.check_whole("Logic");
        project.export(&path);
        project.hold_folder("Logic", paths, bytes);
        self.0.join(name).to_str().unwrap().to_string()
        self.check(project, library)
        std::fs::create_dir_all(root.join("src")).unwrap();
        std::fs::write(self.0.join("src/Lib.antt"), text).unwrap();
        }
    // The cache still has the old hashes.
    /// Checks and exports a library of one file.
    assert!(check("A.antt Lib.antt", b"\0pub mod A\n\0", "same").is_ok());
    build.check_logic();
    build.check_logic();
    build.check_logic();
    build.set_limit(1);
    build.set_limit(1);
    build.set_limit(2);
    build.step("Second", &[&theorem], USE).unwrap();
    build.step("Third", &[], PROOF).unwrap_err();
    fn check(&self, project: Project, cache: &str) -> Result<Vec<u8>, Error> {
    fn check_logic(&self) {
    fn folder(&self, name: &str) -> String {
    fn new(test: &str) -> Build {
    fn set_limit(&self, limit: u32) {
    fn step(&self, library: &str, below: &[&[u8]], text: &str) -> Result<Vec<u8>, Error> {
    for error in [stale, fresh] {
    for file in ["carried/Logic.rests", "records/built-in"] {
    for outcome in [edited, added, removed] {
    let added = check("Lib.antt", b"pub mod A\n\0", "added");
    let build = Build::new("hashed");
    let build = Build::new("kept");
    let build = Build::new("older");
    let check = |paths: &str, bytes: &[u8], cache: &str| {
    let edited = check("A.antt Lib.antt", b"\n\0pub mod A\n\0", "edited");
    let fresh = build.step("Fifth", &[&theorem], USE).unwrap_err();
    let removed = check("A.antt Lib.antt", b"\0pub mod A\n\0", "removed");
    let stale = build.step("Fourth", &[&theorem], USE).unwrap_err();
    let theorem = build.step("First", &[], PROOF).unwrap();
    let write = |file: &str, text: &str| std::fs::write(build.0.join("src").join(file), text).unwrap();
    std::fs::remove_file(build.0.join("src/A.antt")).unwrap();
    write("A.antt", "");
    write("Lib.antt", "pub mod A\n");
    }
    }
    }
    }
    }
    }
    }
    }
    }
    };
";
";
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Steps that share one check of a folder.
/// A test's own folder, with the library `Logic` and each step's cache.
again = is_small
const PROOF: &str = "from Logic use limit
const USE: &str = "from First use is_small
fn refuses_a_folder_that_is_not_as_it_was_hashed() {
fn rejects_a_theorem_about_an_older_folder() {
fn the_cache_has_the_hashes_and_the_built_in_modules() {
from Logic use limit
from Prim.Native.Nat use ◌≤◌
from Prim.Native.Nat use ◌≤◌
impl Build {
is_small = omega
pub again : limit ≤ 1
pub is_small : limit ≤ 1
struct Build(PathBuf);
use antt_facade::Error;
use antt_facade::Files;
use antt_facade::NO_LOCATION;
use antt_facade::Path;
use antt_facade::Project;
use std::path::PathBuf;
}
}
}
}
