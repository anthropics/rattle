// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The artifact-identity oracle: a module LOADED from its checked artifact (docs/packaging.md
//! §4.3a; the binary body of format 10) holds, item for item, the kernel items that
//! ELABORATING it installed — the same names in the same order with the same interface, body and
//! declaration hashes (`antt_text::digest::HashedAsStored`: of the term DAG as built, sharing included)
//! — over the library under lib/, every port tree under port/ and the fixture library `axioms`: every definition (the
//! elaborator's auxiliaries, projection functions and derived definitions among them), every
//! data declaration and every record. The binary body carries each item's reachable nodes one
//! for one, so this holds by construction; the text body it replaced could not promise it (the
//! printer wrote a shared node at each occurrence: 140 of lib's 376 definitions re-hashed
//! differently). This test is what makes
//! "a loaded module is the elaborated module" a checked statement over the real libraries rather
//! than over one test module (antt-elab's tests::modules) and the core fixtures (antt-text's).
//! Each tree is checked twice in fresh sessions against a cache directory of its own — cold
//! (everything elaborated, every artifact written, nothing taken on trust) then warm (everything
//! loaded) — on its own kernel thread, so the oracle costs its largest tree. In both runs the list of axioms, which is made from the
//! reports, is held to what the kernel holds with no body.

use antt_text::digest::HashedAsStored as _;
use std::path::{Path, PathBuf};

#[path = "../../antt-elab/tests/common/internal.rs"]
mod internal;

type Census = Vec<(String, String)>;

/// Every kernel item of a session by name with what identifies its content: a definition's
/// interface and body hashes and level arity, a data declaration's sorts, constructors and hash,
/// a record's hash — definitions by rank, the rest in installation order.
fn census(g: &antt_terms::Globals) -> (Census, Census, Census) {
    let mut defs = Vec::from_iter(g.defs().iter().flatten());
    defs.sort_by_key(|d| d.unfold_rank);
    let defs = (defs.into_iter())
        .map(|d| {
            (
                d.name.to_string(),
                format!(
                    "iface {} body {} levels {}",
                    g.iface_hash(g.lookup(&d.name).expect("held"))
                        .expect("held")
                        .to_hex(),
                    g.body_hash(g.lookup(&d.name).expect("held"))
                        .expect("held")
                        .to_hex(),
                    d.level_params
                ),
            )
        })
        .collect();
    let datas = g
        .datas()
        .iter()
        .flatten()
        .map(|d| {
            let sorts: Vec<&str> = d.sorts.iter().map(|s| &*s.name).collect();
            let cons: Vec<&str> = d.cons.iter().map(|c| &*c.name).collect();
            (
                sorts.join(" | "),
                format!(
                    "cons {} hash {}",
                    cons.join(" "),
                    g.data_hash(d.id).expect("held").to_hex()
                ),
            )
        })
        .collect();
    let records = g
        .records()
        .iter()
        .flatten()
        .map(|r| {
            (
                r.name.to_string(),
                format!("hash {}", g.record_hash(r.id).expect("held").to_hex()),
            )
        })
        .collect();
    (defs, datas, records)
}

/// One tree: cold then warm against a private cache; (items compared, failures).
fn compare_tree(root: &Path, stack: antt_terms::StackBudget) -> (usize, Vec<String>) {
    let project =
        match antt_elab::project::Project::read(&root.join(antt_elab::project::PROJECT_FILE)) {
            Ok(p) => p,
            Err(e) => return (0, vec![e]),
        };
    let tag = root
        .file_name()
        .and_then(|s| s.to_str())
        .unwrap_or("tree")
        .to_string();
    let dir = std::env::temp_dir().join(format!(
        "antt-artifact-identity-{}-{tag}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&dir);
    let opts = || antt_elab::session::CheckOptions {
        cache: Some(antt_elab::session::Cache {
            dir: dir.clone(),
            threads: 2,
        }),
        ..antt_elab::session::CheckOptions::on(stack)
    };
    let canon = |p: &Path| std::fs::canonicalize(p).unwrap_or_else(|_| p.to_path_buf());
    let mut failures = Vec::new();
    let mut compared = 0;
    let mut directory_is_new = true;
    for lib in 0..project.libraries.len() {
        if !canon(project.libraries[lib].src().expect("a library of files"))
            .starts_with(canon(root))
        {
            continue;
        }
        let name = &project.libraries[lib].name;
        let cold = match antt_elab::session::check_library(&project, lib, opts()) {
            Ok(t) => t,
            Err(e) => {
                failures.push(format!("{tag}/{name} cold: {e}"));
                continue;
            }
        };
        // ONE SESSION OVER A NEW DIRECTORY TAKES NOTHING ON TRUST, though it writes its modules' files
        // there as it goes (a host leans on this)
        let on_trust = cold.globals.trust_report().on_trust;
        if std::mem::take(&mut directory_is_new) && !on_trust.is_empty() {
            failures.push(format!(
                "{tag}/{name}: over a new directory the cold run took {} item(s) on trust, {} the first",
                on_trust.len(),
                on_trust[0]
            ));
        }
        let warm = match antt_elab::session::check_library(&project, lib, opts()) {
            Ok(t) => t,
            Err(e) => {
                failures.push(format!("{tag}/{name} warm: {e}"));
                continue;
            }
        };
        failures.extend(internal::in_library(&cold));
        failures.extend(internal::in_library(&warm));
        // the warm run must actually have LOADED what the cold one wrote (a module elaborated
        // both times would agree trivially)
        use antt_elab::session::ModuleOrigin;
        let loaded = warm
            .modules
            .iter()
            .filter(|m| matches!(m.origin, ModuleOrigin::Artifact { .. }))
            .count();
        // (in a tree of two libraries the second one's cold run loads the first one's modules already)
        let cacheable = cold
