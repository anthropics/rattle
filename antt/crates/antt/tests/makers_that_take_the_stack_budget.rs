


            // (a function, which is shown by its address)
            allow_holes: false,
            antt_text::Session::on_stack(stack).globals().limits(),
            arena: None,
            axioms: Default::default(),
            by_statement: true,
            cache: None,
            cache_below: Vec::new(),
            carry: None,
            computed_types: false,
            folds: None,
            for_a_report: false,
            heads: None,
            implicits_shown: false,
            interfaces: Default::default(),
            item_encoder: Default::default(),
            keeps_files: CheckOptions::under(limits).keeps_files,
            keeps_records: CheckOptions::under(limits).keeps_records,
            kernel: None,
            limits
            limits,
            lists_tactics: CheckOptions::under(limits).lists_tactics,
            max_bytes: 8 << 30,
            max_steps: 50_000_000,
            natives: Default::default(),
            no_advice: false,
            normal_form_of: None,
            parts_of_the_goal: Vec::new(),
            passes: Vec::new(),
            places: None,
            progress: None,
            record_info: false,
            session_wanted: true,
            shown(CheckOptions::on(stack)),
            shown(CheckOptions::under(limits))
            shown(CheckOptions::under(limits)),
            shown(options_written_out)
            shows_goals: CheckOptions::under(limits).shows_goals,
            stack,
            types_within: None,
            whole_types: None,
        );
        );
        );
        assert!([true, false].map(|it| (options_written_out.keeps_records)("M", it)) == [true; 2]);
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(Globals::on(stack).limits(), limits);
        assert_eq!(limits, written_out);
        assert_ne!(stack, StackBudget::UNLIMITED);
        let limits = Limits::on(stack);
        let options_written_out = CheckOptions {
        let shown = |options: CheckOptions| format!("{options:?}");
        let written_out = Limits {
        };
        };
    antt_terms::with_large_stack(|stack| {
    });
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `Limits::on`, `Globals::on`, `CheckOptions::on` and `antt_text::Session::on_stack`. `CheckOptions::under` gives the
//! default options around the limits that it is handed.
//! Each of these makers gives the default limits on the stack budget that it is handed:
fn each_maker_gives_the_defaults_on_the_budget_that_it_is_handed() {
use antt_elab::session::CheckOptions;
use antt_terms::store::Limits;
use antt_terms::{Globals, StackBudget};
}
