






            .expect_err("8 MiB do not follow 128,000 levels");
            .normal_form("b7")
         abbrev double : N → N\ndouble z = z\ndouble (s n) = s (s (double n))\n\nabbrev b0 : N\nb0 = 1000\n",
        "data N : Type 0 where\n  z : N\n  s : N → N\n\n\
        (c, whole)
        // (the budget decides, and nothing that an earlier print left behind)
        assert!(c.normal_form("b0").unwrap().starts_with("s (s (s "));
        assert!(c.stopped.is_none() && c.decls.iter().all(|d| d.status == Status::Admitted));
        assert!(c.stopped.is_none() && c.decls.iter().all(|d| d.status == Status::Admitted));
        assert!(refused.message.starts_with(words), "{refused:?}");
        assert_eq!(c.type_of("deep", StackBudget::UNLIMITED).unwrap(), whole);
        assert_eq!(c.type_of("P", small).unwrap(), "N → Type 0");
        assert_eq!(refused.kind, ErrorKind::ResourceLimit);
        assert_eq!(refused.kind, ErrorKind::ResourceLimit);
        assert_eq!(refused.message, words);
        assert_eq!(unknown.kind, ErrorKind::UnknownDefinition);
        let c = check_file_with(&text, options);
        let c = check_file_with(TEXT, options);
        let limits = antt_terms::store::Limits::on(all);
        let options = CheckOptions::on(stack);
        let options = CheckOptions::under(limits);
        let refused = c
        let refused = c.type_of("deep", small).expect_err("2 MiB do not");
        let small = StackBudget::at_thread_entry(2 * StackBudget::MARGIN);
        let stack = StackBudget::at_thread_entry(8 << 20);
        let unknown = c.type_of("shallow", small).expect_err("nothing bears it");
        let whole = c.type_of("deep", all).expect("1 GiB follows 60,000 levels");
        let words = "its normal form is nested too deep to compute on the 8 MiB of stack that antt runs with";
        let words = "its type is nested too deep to print on the 2 MiB of stack";
        text += &format!("\nabbrev b{k} : N\nb{k} = double b{}\n", k - 1);
    );
    antt_terms::with_large_stack(move |_| {
    antt_terms::with_large_stack(move |_| {
    assert!(whole.starts_with("P (s (s (s ") && whole.len() > 60_000 * 3);
    for k in 1..=7 {
    let (c, whole) = antt_terms::with_large_stack(|all| {
    let mut text = String::from(
    }
    });
    });
    });
  s : N → N
  z : N
";
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! computing or printing, and that the text itself checked.
//! Every thread here has the kernel's large stack. Where a small budget is wanted, antt is told of less
//! follow it. The answer is a refusal in words, and no overflow. The words say which step met the limit,
//! stack budget of the thread that prints (`antt_text::print::Printer::new`). Here a text is checked
//! than the thread has, so that a probe that is missing shows as a wrong answer and not as an abort of
//! The plain printer goes as deep as the term that it prints, and whoever makes one hands it the
//! the test program.
//! through the surface language, and a type that it admitted is then asked for on a budget that cannot
/// `antt nf`'s road. The text is shallow and checks on 8 MiB. The normal form of `b7` is 128,000
/// `antt type`'s road. The type is asked for on the thread of the check with its budget, then on
/// A type that is deep as a term and not as a text: a numeral is as many constructors.
/// another thread with a small budget of that thread's, and there with no budget.
/// constructors deep, and the task that computes it meets the stack limit before anything is printed.
abbrev deep : P 60000
abbrev P : N → Type 0
const TEXT: &str = "\
data N : Type 0 where
deep = z
fn a_normal_form_too_deep_to_compute_is_said_to_be_that() {
fn an_admitted_type_too_deep_for_the_asking_threads_budget_is_refused_in_words() {
P n = N
use antt_elab::session::{CheckOptions, Status, check_file_with};
use antt_terms::{ErrorKind, StackBudget};
}
}
