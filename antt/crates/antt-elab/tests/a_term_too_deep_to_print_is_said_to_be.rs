// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The plain printer goes as deep as the term that it prints, and whoever makes one hands it the
//! stack budget of the thread that prints (`antt_text::print::Printer::new`). Here a text is checked
//! through the surface language, and a type that it admitted is then asked for on a budget that cannot
//! follow it. The answer is a refusal in words, and no overflow. The words say which step met the limit,
//! computing or printing, and that the text itself checked.
//!
//! Every thread here has the kernel's large stack. Where a small budget is wanted, antt is told of less
//! than the thread has, so that a probe that is missing shows as a wrong answer and not as an abort of
//! the test program.

use antt_elab::session::{CheckOptions, Status, check_file_with};
use antt_terms::{ErrorKind, StackBudget};

/// A type that is deep as a term and not as a text: a numeral is as many constructors.
const TEXT: &str = "\
data N : Type 0 where
  z : N
  s : N → N

abbrev P : N → Type 0
P n = N

abbrev deep : P 60000
deep = z
";

/// `antt type`'s road. The type is asked for on the thread of the check with its budget, then on
/// another thread with a small budget of that thread's, and there with no budget.
#[test]
fn an_admitted_type_too_deep_for_the_asking_threads_budget_is_refused_in_words() {
    let (c, whole) = antt_terms::with_large_stack(|all| {
        let limits = antt_terms::store::Limits::on(all);
        let options = CheckOptions::under(limits);
        let c = check_file_with(TEXT, options);
        assert!(c.stopped.is_none() && c.decls.iter().all(|d| d.status == Status::Admitted));
        let whole = c.type_of("deep", all).expect("1 GiB follows 60,000 levels");
        (c, whole)
    });
