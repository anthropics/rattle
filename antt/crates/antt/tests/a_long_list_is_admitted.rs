



            assert!(checked.stopped.is_none(), "{:?}", checked.stopped);
            let checked = check_file_with(&src, CheckOptions::on(stack));
            let stack = antt_terms::StackBudget::at_thread_entry(STACK);
            let w = (checked.decls.iter().find(|d| d.name == "w")).expect("the declaration");
            w.errors.first().map(|e| e.kind.name())
         w : List ℕ\nw = {list}\n"
        "data ℕ : Type 0 where\n  zero : ℕ\n\ndata List (A : Type 0) : Type 0 where\n  nil : List A\n  cons : A → List A → List A\n\n\
        .expect("a thread")
        .expect("the check answers");
        .join()
        .spawn(move || {
        .stack_size(STACK)
        })
    );
    assert_eq!(refused, None, "one of the frames of a cell has grown");
    let cells = STACK / BYTES_A_CELL;
    let list = "cons zero (".repeat(cells) + "nil" + &")".repeat(cells);
    let refused = std::thread::Builder::new()
    let src = format!(
#![cfg(target_os = "linux")] // measured on x86-64 Linux
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A ceiling on the stack that a cell of a written list takes. A list is a nest of constructor applications as deep as it is long, and
//! A cell took 4,737 bytes in the tests' profile.
//! of up to 140,000 cells, which 1,024 MiB hold at 7,669 bytes a cell; and its build has larger frames than antt's own release build.
//! the elaborator holds frames for each. A front end may write a static array as such a list,
const BYTES_A_CELL: usize = 5_120;
const STACK: usize = 64 << 20;
fn a_cell_of_a_list_takes_under_five_kibibytes_of_stack() {
use antt_elab::session::{CheckOptions, check_file_with};
}
