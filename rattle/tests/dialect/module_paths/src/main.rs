







    println!("{} {} {}", in_folder::leaf::NAME, plain::near::NAME, plain::inline::far::NAME);
    println!("{} {} {}", renamed::NAME, again::NAME, table::ROWS.len());
    println!("{} {}", system::NAME, system::beside::NAME);
    pub mod leaf;
#[cfg_attr(not(unix), path = "parts/missing.rs")]
#[cfg_attr(unix, path = "parts/unix.rs")]
#[path = "./parts/table.in"]
#[path = "other_name.rs"]
#[path = "other_name.rs"]
#[path = "parts"]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `#[path]` on modules.
fn main() {
mod again;
mod in_folder {
mod plain;
mod renamed;
mod system;
mod table;
}
}
