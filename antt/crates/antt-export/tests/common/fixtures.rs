
                false => {}
                false if p.to_string_lossy().ends_with(".core.antt") => files.push(p),
                true => dirs.push(p),
            let p = e.expect("an entry").path();
            match p.is_dir() {
            }
        for e in std::fs::read_dir(d).expect("a directory of fixtures") {
        }
    assert!(files.len() > 400, "only {} accept fixtures", files.len());
    files
    files.sort();
    let (mut dirs, mut files) = (vec![dir], Vec::new());
    let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../fixtures/accept");
    while let Some(d) = dirs.pop() {
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
/// The core texts under `fixtures/accept`.
pub fn accepted() -> Vec<std::path::PathBuf> {
}
