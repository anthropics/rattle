


            .arg("--agda")
            .arg("--library")
            .arg("--out")
            .arg("--work")
            .arg("M")
            .arg("port")
            .arg(&agda)
            .arg(dir.join("l.agda-lib"))
            .arg(dir.join("src"))
            .arg(dir.join("work"))
            .output()
            .unwrap();
            out.status.success(),
            String::from_utf8_lossy(&out.stderr).into_owned(),
        (
        )
        let out = Command::new(env!("CARGO_BIN_EXE_agda2antt"))
    // (the control: with the file there the stand-in is started, so the mark would have shown it)
    // a stand-in for Agda, which leaves a mark when it is started
    assert!(!mark.exists(), "Agda was started: {said}");
    assert!(!ok && mark.exists(), "{said}");
    assert!(!ok && said.contains("antt-project.json"), "{said}");
    let (agda, mark) = (dir.join("agda"), dir.join("agda-was-started"));
    let (ok, said) = port();
    let (ok, said) = port();
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let dir = std::env::temp_dir().join(format!("agda2antt-first-{}", std::process::id()));
    let port = || {
    let project = r#"{"name": "l"}"#;
    let script = format!("#!/bin/sh\ntouch '{}'\nexit 1\n", mark.display());
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::set_permissions(&agda, std::fs::Permissions::from_mode(0o755)).unwrap();
    std::fs::write(&agda, script).unwrap();
    std::fs::write(dir.join("antt-project.json"), project).unwrap();
    std::fs::write(dir.join("l.agda-lib"), "name: l\ninclude: .\n").unwrap();
    std::fs::write(dir.join("M.agda"), "").unwrap();
    };
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! 'port' runs Agda and then writes modules, whose 'use' paths begin with the name that antt-project.json gives
//! the library. This runs the built program, since the order of the two is `main`'s.
/// library takes long, and its end is no time to learn that a file was missing from the start.
/// With no project file beside the output folder, 'port' says so and Agda is never started: a dump of a large
fn port_asks_for_the_project_file_before_it_runs_agda() {
use std::os::unix::fs::PermissionsExt;
use std::process::Command;
}
