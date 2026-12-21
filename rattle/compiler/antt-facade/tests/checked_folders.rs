// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Steps that share one check of a folder.

use std::path::PathBuf;

use antt_facade::Error;
use antt_facade::Files;
use antt_facade::NO_LOCATION;
use antt_facade::Path;
use antt_facade::Project;

/// A test's own folder, with the library `Logic` and each step's cache.
struct Build(PathBuf);

impl Build {
    fn new(test: &str) -> Build {
        let name = format!("antt-facade-{}-{test}", std::process::id());
        let root = std::env::temp_dir().join(name);
        std::fs::create_dir_all(root.join("src")).unwrap();
        Build(root)
    }

    fn folder(&self, name: &str) -> String {
        self.0.join(name).to_str().unwrap().to_string()
    }

    fn set_limit(&self, limit: u32) {
        let text = format!("from Prim.Native.Nat use ℕ\nabbrev pub limit : ℕ\nlimit = {limit}\n");
        std::fs::write(self.0.join("src/Lib.antt"), text).unwrap();
    }

    fn check(&self, project: Project, cache: &str) -> Result<Vec<u8>, Error> {
        let report = antt_facade::check(project, &self.folder(cache), 2);
        if report.is_accepted() {
            return Ok(report.interface().to_vec());
        }
        Err(report.error(0))
    }

    fn check_logic(&self) {
        let mut project = Project::default();
        project.add_folder("Logic", &self.folder("src"));
        project.check_whole("Logic");

        // An empty interface would say that the check linked a build.
        assert!(!self.check(project, "checked").unwrap().is_empty());
    }

    /// Checks and exports a library of one file.
    fn step(&self, library: &str, below: &[&[u8]], text: &str) -> Result<Vec<u8>, Error> {
        let mut project = Project::default();
        project.add_folder("Logic", &self.folder("src"));
        project.add_cache(&self.folder("checked"));
        below.iter().for_each(|it| project.add_interface(it));

        let (mut path, mut files) = (Path::default(), Files::default());
        path.push(library);
        files.add("Lib.antt", text, NO_LOCATION);
        project.add_files(&path, files);
        project.export(&path);
        self.check(project, library)
    }
}

#[test]
fn refuses_a_folder_that_is_not_as_it_was_hashed() {
    let build = Build::new("hashed");
