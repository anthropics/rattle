





                    .is_some_and(|rest| rest.starts_with([' ', '.']))
                "  {} — first stale read: {:?} {} {:?}",
                &d.globals,
                &d.table,
                &gr.reads,
                &x.name,
                &x.noted,
                &y.name,
                &y.noted,
                &|n: &str| by_name2.get(n).copied(),
                gr.name, r.kind, r.name, r.hash
                x.auxiliary.len()
                x.span,
                x.status,
                x.steps,
                y.auxiliary.len()
                y.span,
                y.status,
                y.steps,
                || n.strip_prefix(own.as_str())
            "*ℤ_comm"
            "*ℤ_comm"
            "+ℤ-suc_ℤ",
            "+ℤ-suc_ℤ",
            "+ℤ_comm",
            "+ℤ_comm",
            "+ℤ_idl",
            "+ℤ_idl",
            "group {} records reads of its own items: {leaked:?}",
            "group {}: read {:?} does not hold in its own session",
            "minus_one_plus_three",
            "minus_one_plus_three",
            "neg_ℤ-pred_ℤ",
            "neg_ℤ-pred_ℤ",
            "neg_ℤ-suc_ℤ",
            "neg_ℤ-suc_ℤ",
            "negsuc+pos_suc",
            "negsuc+pos_suc",
            "negsuc-eq",
            "negsuc-eq",
            "pos-+ℤ-pos",
            "pos-+ℤ-pos",
            "pos_suc+negsuc",
            "pos_suc+negsuc",
            "pred-suc",
            "pred-suc",
            "suc-pred",
            "suc-pred",
            "suc_ℤ",
            "suc_ℤ-*ℤ",
            "suc_ℤ-*ℤ",
            "warm ≠ fresh for {}",
            "ℤ_ind",
            "ℤ_ind",
            &a.globals,
            &a.table,
            &d.globals,
            &d.table,
            &gr.reads,
            &gr.reads,
            &|n: &str| by_name.get(n).copied(),
            &|n: &str| by_name2.get(n).copied(),
            (
            (
            (&x.name, x.status, x.span, x.steps),
            (&y.name, y.status, y.span, y.steps)
            )
            ),
            ),
            );
            .collect();
            .filter(|n| is_own(n))
            .find(|g| !g.reads.is_empty())
            .is_some()
            .iter()
            .iter()
            .map(|g| (&g.name, &g.reads[..g.reads.len().min(5)]))
            .map(|r| &*r.name)
            .reads
            antt_elab::incr::first_stale_read(
            dir: dir.clone(),
            eprintln!(
            gr.name
            gr.name,
            leaked.is_empty(),
            n == own
            stale
            stale.is_none(),
            threads: 0,
            x.name
        "a cold check reused something"
        "groups of the ORIGINAL whose reads fail against the EDITED session: {stale_after_edit:?}"
        "keys differ between two elaborations of the same text"
        "keys that changed under a one-body edit: {changed:?}"
        "lib/src/Int.antt no longer contains the clause this test edits: suc_ℤ (negsuc (suc n)) = negsuc n"
        "re-elaborated on an unchanged text: {elaborated:?}"
        "suc_ℤ (negsuc (suc n)) = let r : ℤ = negsuc n in r",
        "suc_ℤ (negsuc (suc n)) = let r : ℤ = negsuc n in r",
        "suc_ℤ (negsuc (suc n)) = negsuc n",
        "suc_ℤ (negsuc (suc n)) = negsuc n",
        "the groups invalidated by editing suc_ℤ's body"
        "what a one-body edit re-elaborated"
        "{:?}",
        "{} groups, {} with reads; e.g. {:?}",
        ) {
        );
        );
        );
        );
        );
        .canonicalize()
        .canonicalize()
        .collect();
        .collect();
        .collect();
        .collect();
        .collect();
        .collect();
        .collect();
        .collect();
        .count();
        .decls
        .decls
        .expect("lib/src")
        .expect("lib/src")
        .filter(|(x, y)| x != y)
        .filter(|d| !d.reused)
        .filter(|d| !d.reused)
        .filter(|gr| {
        .filter(|g| !g.reads.is_empty())
        .group_records
        .group_records
        .group_records
        .group_records
        .group_records
        .group_records
        .iter()
        .iter()
        .iter()
        .iter()
        .iter()
        .iter()
        .iter()
        .iter()
        .iter()
        .join("../../lib/src")
        .join("../../lib/src")
        .join("Int.antt");
        .join("Int.antt");
        .map(|(x, _)| x.0.as_str())
        .map(|d| d.name.as_str())
        .map(|d| d.name.as_str())
        .map(|gr| gr.name.as_str())
        .map(|g| (g.name.clone(), g.key))
        .map(|g| (g.name.clone(), g.key))
        .map(|g| (g.name.clone(), g.key))
        .map(|g| (g.name.clone(), g.key))
        .zip(&kd)
        // ("Int.ℤ.elim", "Int.f.@where.g", …)
        // its declaration, its constructors ("Int.ℤ pos"), its derived and auxiliary items
        ],
        ],
        a.decls.iter().all(|d| !d.reused),
        a.group_records
        a.group_records.len(),
        allow_holes: false,
        allow_holes: false,
        assert!(
        assert!(
        assert!(was.is_none(), "two globals share the stable name {name}");
        assert_eq!(
        assert_eq!(
        axioms: Default::default(),
        axioms: Default::default(),
        by_name2.insert(antt_elab::incr::stable_name(&d.table, &d.globals, g), g);
        by_statement: true,
        by_statement: true,
        cache: Some(antt_elab::session::Cache {
        cache: Some(antt_elab::session::Cache { dir, threads: 0 }),
        cache_below: Vec::new(),
        cache_below: Vec::new(),
        carry: None,
        carry: None,
        changed,
        computed_types: false,
        computed_types: false,
        d.decls.iter().find(|x| !x.errors.is_empty())
        d.stopped.is_none() && d.decls.iter().all(|x| x.errors.is_empty()),
        elaborated,
        elaborated.is_empty(),
        folds: None,
        folds: None,
        for_a_report: false,
        for_a_report: false,
        heads: None,
        heads: None,
        if let Some(r) = antt_elab::incr::first_stale_read(
        implicits_shown: false,
        implicits_shown: false,
        interfaces: Default::default(),
        interfaces: Default::default(),
        item_encoder: Default::default(),
        item_encoder: Default::default(),
        ka, kb,
        keeps_files: |_| true,
        keeps_files: |_| true,
        keeps_records: |_, _| true,
        keeps_records: |_, _| true,
        kernel: None,
        kernel: None,
        let _ = std::fs::remove_dir_all(&c.dir);
        let g = antt_elab::ast::GlobalId(i as u32);
        let g = antt_elab::ast::GlobalId(i as u32);
        let is_own = |n: &str| {
        let leaked: Vec<&str> = gr
        let name = antt_elab::incr::stable_name(&a.table, &a.globals, g);
        let own = format!("Int.{}", gr.name);
        let stale = antt_elab::incr::first_stale_read(
        let was = by_name.insert(name.clone(), g);
        limits: antt_terms::store::Limits::on(antt_terms::StackBudget::UNLIMITED),
        limits: antt_terms::store::Limits::on(antt_terms::StackBudget::UNLIMITED),
        lists_tactics: |_| false,
        lists_tactics: |_| false,
        natives: antt_terms::native::NativeSet::default(),
        natives: antt_terms::native::NativeSet::default(),
        no_advice: false,
        no_advice: false,
        normal_form_of: None,
        normal_form_of: None,
        parts_of_the_goal: Vec::new(),
        parts_of_the_goal: Vec::new(),
        passes: Vec::new(),
        passes: Vec::new(),
        places: None,
        places: None,
        progress: None,
        progress: None,
        record_info: false,
        record_info: false,
        session_wanted: true,
        session_wanted: true,
        shows_goals: |_, _| true,
        shows_goals: |_, _| true,
        stale_after_edit,
        text2, text,
        types_within: None,
        types_within: None,
        vec![
        vec![
        vec!["suc_ℤ"],
        whole_types: None,
        whole_types: None,
        with_reads,
        }
        })
        }),
        };
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    // 1. cold: everything elaborated, records written
    // 2. same text again: everything installed
    // 3. edit sucℤ's body: it and its body-readers elaborate, the rest install
    // 4. and that equals a FRESH check of the edited text (no cache), reused marks apart
    // a cache of this test's own (the other test's runs must not feed it)
    // a comment changes no key
    // a stale read against the new session, while the ones that never mention it keep holding
    // and every recorded read HOLDS against the very session that produced it (the validity
    // and the edited group's own key changed while the others' did not
    // check the reuse rule runs; a read that fails here could never let a record be reused)
    // exactly the groups whose recorded reads include sucℤ's BODY go stale (the others that
    // mention sucℤ read its interface only); the list is this file's unfolders of sucℤ
    // most groups read something (the prelude at least); print a census for the log
    // no group records a read of its OWN declaration (its later tasks read what it just admitted;
    // printed so that two separate runs (processes) of this test can be compared by eye or by
    // reads are recorded only when a cache is in use (records are consulted through one): a
    // scratch directory, distinct per test process
    // script: a key must not depend on anything of the process (addresses, ids, hash seeds)
    // the other direction: change ONE declaration's body (sucℤ's last clause, to an equal term
    // the scratch cache directory this test's sessions wrote
    // those are filtered when the group is sealed)
    // written differently — still admitted) and the declarations that READ sucℤ's body must have
    assert!(
    assert!(
    assert!(
    assert!(!a.group_records.is_empty(), "no groups recorded");
    assert!(a.stopped.is_none());
    assert!(a.stopped.is_none(), "{:?}", a.stopped);
    assert!(b.stopped.is_none(), "{:?}", b.stopped);
    assert!(c.stopped.is_none());
    assert!(with_reads > 0);
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(b.decls.len(), n);
    assert_eq!(c.decls.len(), f.decls.len());
    assert_eq!(ka, kc, "a leading comment changed a key");
    assert_eq!(keys.len(), ka.len(), "two groups of one file share a key");
    assert_ne!(
    CheckOptions {
    eprintln!(
    eprintln!(
    eprintln!("KEYS: {:?}", ka.iter().take(4).collect::<Vec<_>>());
    for (x, y) in a.decls.iter().zip(&b.decls) {
    for (x, y) in c.decls.iter().zip(&f.decls) {
    for gr in &a.group_records {
    for gr in &a.group_records {
    for gr in &a.group_records {
    for i in 0..a.table.len() {
    for i in 0..d.table.len() {
    fresh_opts.cache = None;
    if let Some(c) = opts().cache {
    keys.dedup();
    keys.sort_by_key(|d| d.expect("the module has a pack").0);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let a = internal::none_in(&root, check_path(&root, &text, opts()));
    let a = internal::none_in(&root, check_path(&root, &text, opts()));
    let b = check_path(&root, &text, opts());
    let b = check_path(&root, &text, opts());
    let c = check_path(&root, &format!("-- a leading comment\n{text}"), opts());
    let c = check_path(&root, &text2, opts());
    let changed: Vec<&str> = ka
    let d = check_path(&root, &text2, opts());
    let dir = std::env::temp_dir().join(format!("antt-incr-reuse-{}", std::process::id()));
    let dir = std::env::temp_dir().join(format!("antt-incr-smoke-{}", std::process::id()));
    let elaborated: Vec<&str> = b
    let elaborated: Vec<&str> = c
    let f = check_path(&root, &text2, fresh_opts);
    let ka: Vec<_> = a
    let kb: Vec<_> = b
    let kc: Vec<_> = c
    let kd: Vec<_> = d
    let mut by_name = antt_elab::hash::Map::new();
    let mut by_name2 = antt_elab::hash::Map::new();
    let mut fresh_opts = opts();
    let mut keys: Vec<_> = ka.iter().map(|(_, k)| *k).collect();
    let n = a.decls.len();
    let opts = || CheckOptions {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
    let stale_after_edit: Vec<&str> = a
    let text = std::fs::read_to_string(&root).expect("lib/src/Int.antt");
    let text = std::fs::read_to_string(&root).expect("lib/src/Int.antt");
    let text2 = text.replace(
    let text2 = text.replace(
    let with_reads = a
    }
    }
    }
    }
    }
    }
    }
    }
    }
    };
#[path = "../../antt-elab/tests/common/internal.rs"]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! and a one-body edit makes exactly that group's key change and its body readers' reads stale;
//! fresh `--no-cache` check's.
//! function of the scoped group (the same file elaborated twice gives the same keys; every key
//! in a file is distinct), some group has reads, every read holds in the session that made it,
//! one-body edit re-elaborates exactly that group and its unfolders, and the result equals a
//! The read recorder and group key (antt-elab `incr`), smoke-tested on the library: keys are a
//! then the reuse rule end to end on the same file: a second check installs every group, the
/// exactly sucℤ and its eight body-readers are elaborated and the rest installed; and the
/// group from the first's records (nothing elaborated, same verdicts); after editing sucℤ's body
/// reports equal a FRESH check's of the edited text apart from the reused marks and wall times.
/// The reuse rule end to end on lib/src/Int.antt: a second check of the same text installs every
fn groups_are_reused_and_reuse_equals_fresh() {
fn keys_are_stable_and_reads_are_recorded() {
fn opts() -> CheckOptions {
mod internal;
use antt_elab::session::{CheckOptions, check_path};
}
}
}
