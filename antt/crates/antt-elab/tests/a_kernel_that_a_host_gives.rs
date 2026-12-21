






            ..CheckOptions::on(stack)
            cache,
            kernel: name.map(|name| Given { name, behind }),
            ModuleOrigin::Artifact { .. } => true,
            ModuleOrigin::Source | ModuleOrigin::SourceCached => !trust.on_trust.is_empty(),
            other => panic!("{other:?}: {:?}", m.decls),
        "{refused}"
        (cached, is_clean(&trust))
        .expect_err("no kernel");
        .load("x : Type 1\nx = Type 0\n")
        assert!(m.decls.iter().all(|d| d.status == Status::Admitted));
        dir: dir.into(),
        let all = check_modules(&["l.M".into()], &mut modules, opts).expect("opens");
        let cached = match &m.origin {
        let m = all.module("l.M").expect("its report");
        let mut modules = MemoryModules([text].into_iter().collect());
        let opts = CheckOptions {
        let text = "data T : Type 0 where\n  t : T\n\nx : T\nx = t\n";
        let text = ("l.M".to_string(), text.to_string());
        let trust = trust_but_for_idle_axioms(&all.globals);
        refused.to_string().contains("kernel::core_session"),
        threads: 0,
        };
        };
    );
    antt_terms::with_large_stack(move |stack| {
    assert!(
    assert_eq!(cached, [false, true, false, true, false]);
    assert_eq!(check(None, None), (false, true));
    assert_eq!(check(None, Some("other")), (false, false));
    Cache, CheckOptions, MemoryModules, ModuleOrigin, Status, check_modules,
    g.before(TrustedAdmission::granted_by_the_user(), Client::of(judge()))
    let cache = cache.map(|dir| Cache {
    let cached = names.map(|name| check(Some(&dir), name).0);
    let dir = std::env::temp_dir().join(format!("antt-given-kernel-{}", std::process::id()));
    let mut session = antt_text::Session::on_stack(antt_terms::StackBudget::UNLIMITED);
    let names = [Some("a"), Some("a"), None, None, Some("b")];
    let refused = session
    std::fs::remove_dir_all(&dir).expect("removed");
    trust_but_for_idle_axioms,
    })
    });
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `CheckOptions::kernel`: the kernel is asked, its word is not taken for the judge's, and the cache keeps kernels apart.
/// Whether anything came from the cache, and whether the session is clean.
fn a_session_with_no_kernel_says_so() {
fn behind(g: Globals) -> Globals {
fn check(cache: Option<&std::path::Path>, name: Option<&'static str>) -> (bool, bool) {
fn the_cache_keeps_kernels_apart() {
fn the_judge_alone_is_clean() {
use antt_elab::session::kernel::{Given, is_clean, judge};
use antt_elab::session::{
use antt_terms::Globals;
use antt_terms::trust::TrustedAdmission;
use antt_text::door::client::Client;
}
}
}
}
}
};
