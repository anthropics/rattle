






                            .any(|e| e.path().extension().and_then(|x| x.to_str()) == Some("antt"))
                        "{tag}/{name}: {kind} {cn} differs loaded vs elaborated\n  elaborated: {cc}\n  loaded:     {wc}"
                        .expect("held")
                        .expect("held")
                        .to_hex(),
                        .to_hex(),
                        rd.flatten()
                    "cons {} hash {}",
                    "iface {} body {} levels {}",
                    "{tag}/{name}: {} {kind}(s) elaborated, {} loaded",
                    (root, n, f)
                    ));
                    break;
                    c.len(),
                    cons.join(" "),
                    d.level_params
                    failures.push(format!(
                    failures.push(format!("{tag}/{name}: {kind} order: {cn} vs {wn}"));
                    g.body_hash(g.lookup(&d.name).expect("held"))
                    g.data_hash(d.id).expect("held").to_hex()
                    g.iface_hash(g.lookup(&d.name).expect("held"))
                    let (n, f) = compare_tree(&root, stack);
                    m.origin,
                    ModuleOrigin::SourceCached | ModuleOrigin::Artifact { .. }
                    std::fs::read_dir(p.with_extension("")).is_ok_and(|rd| {
                    w.len()
                    })
                "{tag}/{name}: over a new directory the cold run took {} item(s) on trust, {} the first",
                "{tag}/{name}: the axioms listed: {:?} elaborated, {:?} loaded; held by the kernel with no body: {:?} elaborated, {:?} loaded",
                "{tag}/{name}: the cold run cached or loaded {cacheable} module(s), the warm run loaded {loaded}"
                "{tag}/{name}: the warm run parsed {} module source(s) but elaborated only {elaborated} and only {with_submodules} have sub-modules",
                )
                ));
                ),
                ),
                antt_terms::with_large_stack(move |stack| {
                compared += 1;
                continue;
                continue;
                d.name.to_string(),
                failures.push(format!(
                failures.push(format!("{tag}/{name} cold: {e}"));
                failures.push(format!("{tag}/{name} warm: {e}"));
                format!(
                format!(
                format!("hash {}", g.record_hash(r.id).expect("held").to_hex()),
                held(&cold),
                held(&warm)
                if cc != wc {
                if cn != wn {
                listed(&cold),
                listed(&warm),
                m.path.as_ref().is_some_and(|p| {
                matches!(
                on_trust.len(),
                on_trust[0]
                r.name.to_string(),
                sorts.join(" | "),
                warm.sources_parsed
                }
                }
                })
                })
            "ARTIFACT-IDENTITY-ORACLE: {n} item(s) compared under {}",
            "ARTIFACT-IDENTITY-ORACLE: {tag}/{name}: warm run parsed {} of {} module(s) ({with_submodules} with sub-modules)",
            "ARTIFACT-IDENTITY-ORACLE: {tag}/{name}: {loaded} module(s) loaded; {} definitions, {} data declarations, {} records identical",
            "ARTIFACT-IDENTITY-ORACLE: {} failure(s):\n{}",
            (
            (
            (
            )
            )
            )
            ));
            ));
            ));
            ));
            .collect();
            .count();
            .count();
            .count();
            .filter(|m| matches!(m.origin, ModuleOrigin::Artifact { .. }))
            .filter(|m| {
            .filter(|m| {
            .filter(|p| p.join(antt_elab::project::PROJECT_FILE).exists())
            .flatten()
            .iter()
            .iter()
            .iter()
            .join()
            .map(|e| e.path())
            .modules
            .modules
            .modules
            .starts_with(canon(root))
            .unwrap_or_else(|panic| std::panic::resume_unwind(panic));
            // (what the modules declare, and the built-in axioms on which they rest)
            census(&warm.globals).0.len(),
            census(&warm.globals).1.len(),
            census(&warm.globals).2.len()
            continue;
            dir: dir.clone(),
            Err(e) => return (0, vec![e]),
            Err(e) => {
            Err(e) => {
            failures.join("\n")
            failures.len(),
            failures.push(format!(
            failures.push(format!(
            failures.push(format!(
            failures.push(format!(
            for ((cn, cc), (wn, wc)) in c.iter().zip(&w) {
            if c.len() != w.len() {
            let all = antt_elab::session::axioms_rested_on(&t.modules);
            let assumed = antt_elab::session::trust_but_for_idle_axioms(&t.globals).assumed;
            let cons: Vec<&str> = d.cons.iter().map(|c| &*c.name).collect();
            let sorts: Vec<&str> = d.sorts.iter().map(|s| &*s.name).collect();
            names
            names.sort();
            Ok(p) => p,
            Ok(t) => t,
            Ok(t) => t,
            root.display()
            sorted(all.iter().map(|a| a.whole_name()).collect())
            sorted(assumed.iter().map(|name| name.to_string()).collect())
            std::thread::spawn(move || {
            threads: 2,
            warm.modules.len()
            warm.sources_parsed,
            || listed(&cold) != held(&cold)
            || listed(&warm) != held(&warm)
            }
            }
            }
            }
            })
            })
            })
        "antt-artifact-identity-{}-{tag}",
        );
        );
        );
        );
        ..antt_elab::session::CheckOptions::on(stack)
        .and_then(|s| s.to_str())
        .collect();
        .collect();
        .collect();
        .collect();
        .datas()
        .file_name()
        .flatten()
        .flatten()
        .into_iter()
        .iter()
        .iter()
        .map(|d| {
        .map(|d| {
        .map(|root| {
        .map(|r| {
        .records()
        .to_string();
        .unwrap_or("tree")
        // (in a tree of two libraries the second one's cold run loads the first one's modules already)
        // and the warm run PARSED no module it loaded (format 11: the import graph is built from
        // both times would agree trivially)
        // ONE SESSION OVER A NEW DIRECTORY TAKES NOTHING ON TRUST, though it writes its modules' files
        // the artifacts' recorded import lists) — only those it elaborated again, if any, and
        // the list of axioms is the same loaded as elaborated, and each time it names what the kernel holds with no body, and no more
        // the warm run must actually have LOADED what the cold one wrote (a module elaborated
        // there as it goes (a host leans on this)
        // those the sub-namespace rule must read because the library has a sub-module of them
        cache: Some(antt_elab::session::Cache {
        compared += n;
        eprintln!(
        eprintln!(
        eprintln!(
        failures.extend(f);
        failures.extend(internal::in_library(&cold));
        failures.extend(internal::in_library(&warm));
        for (kind, c, w) in [("definition", cd, wd), ("data", cx, wx), ("record", cr, wr)] {
        here.join("../../fixtures/surface/libraries/axioms"),
        here.join("../../lib"),
        if !canon(project.libraries[lib].src().expect("a library of files"))
        if listed(&cold) != listed(&warm)
        if loaded != cacheable || loaded == 0 {
        if std::mem::take(&mut directory_is_new) && !on_trust.is_empty() {
        if warm.sources_parsed > elaborated + with_submodules {
        let (cd, cx, cr) = census(&cold.globals);
        let (root, n, f) = w
        let (wd, wx, wr) = census(&warm.globals);
        let cacheable = cold
        let cold = match antt_elab::session::check_library(&project, lib, opts()) {
        let elaborated = warm.modules.len() - loaded;
        let held = |t: &antt_elab::session::LibraryChecked| {
        let listed = |t: &antt_elab::session::LibraryChecked| {
        let loaded = warm
        let mut trees: Vec<PathBuf> = rd
        let name = &project.libraries[lib].name;
        let on_trust = cold.globals.trust_report().on_trust;
        let sorted = |mut names: Vec<String>| {
        let warm = match antt_elab::session::check_library(&project, lib, opts()) {
        let with_submodules = warm
        match antt_elab::project::Project::read(&root.join(antt_elab::project::PROJECT_FILE)) {
        panic!(
        roots.extend(trees);
        std::process::id()
        trees.sort();
        use antt_elab::session::ModuleOrigin;
        {
        {
        }
        }
        }
        }
        }
        }
        })
        })
        })
        })
        }),
        };
        };
        };
        };
        };
        };
    (compared, failures)
    (defs, datas, records)
    ));
    ];
    assert!(compared > 0, "no items compared");
    defs.sort_by_key(|d| d.unfold_rank);
    for lib in 0..project.libraries.len() {
    for w in workers {
    if !failures.is_empty() {
    if let Ok(rd) = std::fs::read_dir(here.join("../../port")) {
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let canon = |p: &Path| std::fs::canonicalize(p).unwrap_or_else(|_| p.to_path_buf());
    let datas = g
    let defs = (defs.into_iter())
    let dir = std::env::temp_dir().join(format!(
    let here = Path::new(env!("CARGO_MANIFEST_DIR"));
    let mut compared = 0;
    let mut compared = 0;
    let mut defs = Vec::from_iter(g.defs().iter().flatten());
    let mut directory_is_new = true;
    let mut failures = Vec::new();
    let mut failures = Vec::new();
    let mut roots = vec![
    let opts = || antt_elab::session::CheckOptions {
    let project =
    let records = g
    let tag = root
    let workers: Vec<_> = roots
    }
    }
    }
    }
    };
#[path = "../../antt-elab/tests/common/internal.rs"]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! "a loaded module is the elaborated module" a checked statement over the real libraries rather
//! (everything elaborated, every artifact written, nothing taken on trust) then warm (everything
//! data declaration and every record. The binary body carries each item's reachable nodes one
//! declaration hashes (`antt_text::digest::HashedAsStored`: of the term DAG as built, sharing included)
//! differently). This test is what makes
//! Each tree is checked twice in fresh sessions against a cache directory of its own — cold
//! ELABORATING it installed — the same names in the same order with the same interface, body and
//! elaborator's auxiliaries, projection functions and derived definitions among them), every
//! for one, so this holds by construction; the text body it replaced could not promise it (the
//! loaded) — on its own kernel thread, so the oracle costs its largest tree. In both runs the list of axioms, which is made from the
//! printer wrote a shared node at each occurrence: 140 of lib's 376 definitions re-hashed
//! reports, is held to what the kernel holds with no body.
//! than over one test module (antt-elab's tests::modules) and the core fixtures (antt-text's).
//! The artifact-identity oracle: a module LOADED from its checked artifact (docs/packaging.md
//! §4.3a; the binary body of format 10) holds, item for item, the kernel items that
//! — over the library under lib/, every port tree under port/ and the fixture library `axioms`: every definition (the
/// a record's hash — definitions by rank, the rest in installation order.
/// Every kernel item of a session by name with what identifies its content: a definition's
/// interface and body hashes and level arity, a data declaration's sorts, constructors and hash,
/// on its own kernel thread.
/// One tree: cold then warm against a private cache; (items compared, failures).
/// The library under lib/, every port tree under port/, and the fixture library `axioms`, each
fn artifact_identity_oracle() {
fn census(g: &antt_terms::Globals) -> (Census, Census, Census) {
fn compare_tree(root: &Path, stack: antt_terms::StackBudget) -> (usize, Vec<String>) {
mod internal;
type Census = Vec<(String, String)>;
use antt_text::digest::HashedAsStored as _;
use std::path::{Path, PathBuf};
}
}
}
