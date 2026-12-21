// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `CheckOptions::kernel`: the kernel is asked, its word is not taken for the judge's, and the cache keeps kernels apart.

use antt_elab::session::kernel::{Given, is_clean, judge};
use antt_elab::session::{
    Cache, CheckOptions, MemoryModules, ModuleOrigin, Status, check_modules,
    trust_but_for_idle_axioms,
};
use antt_terms::Globals;
use antt_terms::trust::TrustedAdmission;
use antt_text::door::client::Client;

fn behind(g: Globals) -> Globals {
    g.before(TrustedAdmission::granted_by_the_user(), Client::of(judge()))
}

/// Whether anything came from the cache, and whether the session is clean.
fn check(cache: Option<&std::path::Path>, name: Option<&'static str>) -> (bool, bool) {
    let cache = cache.map(|dir| Cache {
        dir: dir.into(),
        threads: 0,
    });
    antt_terms::with_large_stack(move |stack| {
        let text = "data T : Type 0 where\n  t : T\n\nx : T\nx = t\n";
        let text = ("l.M".to_string(), text.to_string());
        let opts = CheckOptions {
            cache,
            kernel: name.map(|name| Given { name, behind }),
            ..CheckOptions::on(stack)
        };
        let mut modules = MemoryModules([text].into_iter().collect());
        let all = check_modules(&["l.M".into()], &mut modules, opts).expect("opens");
        let m = all.module("l.M").expect("its report");
        let trust = trust_but_for_idle_axioms(&all.globals);
