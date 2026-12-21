






        Path::new(self.0)
    fn as_ref(&self) -> &Path {
    let joined: PathBuf = vec![Place("a"), Place("/b"), Place("c/"), Place("d")].into_iter().collect();
    let mut pushed = PathBuf::from("x");
    println!("{:?}", pushed.join(Place("z")));
    println!("{joined:?}");
    println!("{}", std::fs::metadata(Place("/")).unwrap().is_dir());
    println!("{}", std::fs::read(&Place("/no/such/file")).is_err());
    pushed.push(Place("y"));
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A program's own type can be passed as a path.
fn main() {
impl AsRef<Path> for Place {
struct Place(&'static str);
use std::path::{Path, PathBuf};
}
}
