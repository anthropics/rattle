




                .unwrap_or_else(|why| panic!("{name}: {why}"));
                Err(e) => unparsed.push(format!("{name}:{}", e.render(&src))),
                Ok(_) => unformatted.push(name),
                Ok(out) if out == src => {}
                roots.push(lib.src().expect("a library of files").to_path_buf());
            "library source root {} does not exist (a root declared by lib/ or a port's {})",
            "{} library file(s) are not in `antt fmt`'s canonical form; from antt's folder run:\n  cargo run -p antt -- fmt {}\n",
            "{} library file(s) do not parse, so their formatting cannot be checked:\n  {}\n",
            && !p.to_string_lossy().ends_with(".core.antt")
            .map(|r| r.display().to_string())
            .unwrap_or_else(|_| p.display().to_string())
            antt_elab::project::Project::read(&tree.join(antt_elab::project::PROJECT_FILE))?;
            antt_elab::project::PROJECT_FILE
            if canon(lib.src().expect("a library of files")).starts_with(canon(&tree)) {
            let (plugins, width) = (Default::default(), antt_elab::fmt::WIDTH);
            let brought = antt_elab::session::operators::of_file(&path, &src, natives, stack)
            let natives = antt_terms::native::NativeSet::none_of(registry);
            let registry = antt_terms::native::NativeRegistry::new(antt_native::ALL);
            let src = std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{name}: {e}"));
            match antt_elab::fmt::format_among(&src, stack, &plugins, &brought, width) {
            out.push(p);
            rel(root),
            root.is_dir(),
            surface_files(&p, out);
            unformatted.join(" ")
            unformatted.len(),
            unparsed.join("\n  ")
            unparsed.len(),
            }
            }
        !files.is_empty(),
        "FMT-CLEAN: {} file(s) under {} root(s): {}",
        "no .antt files under the library source roots {}",
        (unformatted, unparsed)
        ));
        ));
        );
        .collect();
        .filter(|p| p.join(antt_elab::project::PROJECT_FILE).exists())
        .flatten()
        .map(|e| e.path())
        .map_err(|e| format!("cannot read {}: {e}", port.display()))?
        assert!(
        files.len(),
        for (name, path) in named {
        for lib in &project.libraries {
        if p.is_dir() {
        let mut unformatted = Vec::new();
        let mut unparsed = Vec::new();
        let project =
        msg.push_str(&format!(
        msg.push_str(&format!(
        p.strip_prefix(&antt)
        return;
        roots.iter().map(|r| rel(r)).collect::<Vec<_>>().join(", ")
        roots.iter().map(|r| rel(r)).collect::<Vec<_>>().join(", ")
        roots.len(),
        surface_files(root, &mut files);
        {
        }
        }
        }
        } else if p.extension().and_then(|e| e.to_str()) == Some("antt")
    );
    );
    // `antt fmt` does
    // the formatter recurses as deep as the brackets it reads; give it the kernel's stack, as
    assert!(
    assert!(msg.is_empty(), "{msg}");
    entries.sort();
    eprintln!(
    for p in entries {
    for root in &roots {
    for tree in trees {
    if !unformatted.is_empty() {
    if !unparsed.is_empty() {
    let (unformatted, unparsed) = antt_terms::with_large_stack(move |stack| {
    let antt = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let canon = |p: &Path| std::fs::canonicalize(p).unwrap_or_else(|_| p.to_path_buf());
    let mut entries: Vec<PathBuf> = rd.flatten().map(|e| e.path()).collect();
    let mut files = Vec::new();
    let mut msg = String::new();
    let mut roots = Vec::new();
    let mut trees: Vec<PathBuf> = std::fs::read_dir(&port)
    let named: Vec<(String, PathBuf)> = files.into_iter().map(|f| (rel(&f), f)).collect();
    let Ok(rd) = std::fs::read_dir(dir) else {
    let port = antt.join("port");
    let rel = |p: &Path| {
    let roots = library_roots(&antt).unwrap_or_else(|e| panic!("{e}"));
    Ok(roots)
    roots.push(antt.join("crates/antt-native/modules"));
    trees.insert(0, antt.join("lib"));
    trees.insert(1, antt.join("lib/native"));
    trees.insert(2, antt.join("lib/native-text"));
    trees.insert(3, antt.join("lib/reals"));
    trees.insert(4, antt.join("lib/reals-classical"));
    trees.insert(5, antt.join("lib/solver"));
    trees.insert(6, antt.join("lib/solver/examples"));
    trees.push(antt.join("tools/arith"));
    trees.sort();
    }
    }
    }
    }
    }
    });
    };
    };
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! directory). A port's `overrides/` keep the signatures as the translator writes them. This is guarantee (3) of
//! docs/elaborator/s7-report-and-formatter.md §7.5, which also says what is exempt (the
//! Every library source file must already be in `antt fmt`'s canonical form: antt's own lib/ and
//! fixtures) and why. A failure names the files and the command that fixes them.
//! the libraries below it, the native extensions' modules, each port tree's own libraries (the source roots its antt-project.json declares under its own
/// from another tree, by relative path, is that tree's to check). A port directory with modules but no project file, and a library no tree
/// holds, are port_gate's failures (tests/port_gate.rs, same test run), so not re-checked here.
/// project file, the source roots of the libraries that tree holds itself (a library it lists
/// The roots held to the canonical form: the native extensions' modules, and for lib/, the libraries below it and every tree under port/ that has a
fn library_roots(antt: &Path) -> Result<Vec<PathBuf>, String> {
fn library_sources_are_formatted() {
fn surface_files(dir: &Path, out: &mut Vec<PathBuf>) {
use std::path::{Path, PathBuf};
}
}
}
