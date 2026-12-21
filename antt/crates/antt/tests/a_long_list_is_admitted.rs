// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A ceiling on the stack that a cell of a written list takes. A list is a nest of constructor applications as deep as it is long, and
//! the elaborator holds frames for each. A front end may write a static array as such a list,
//! of up to 140,000 cells, which 1,024 MiB hold at 7,669 bytes a cell; and its build has larger frames than antt's own release build.
//! A cell took 4,737 bytes in the tests' profile.
#![cfg(target_os = "linux")] // measured on x86-64 Linux

use antt_elab::session::{CheckOptions, check_file_with};

const STACK: usize = 64 << 20;
const BYTES_A_CELL: usize = 5_120;

#[test]
fn a_cell_of_a_list_takes_under_five_kibibytes_of_stack() {
    let cells = STACK / BYTES_A_CELL;
    let list = "cons zero (".repeat(cells) + "nil" + &")".repeat(cells);
