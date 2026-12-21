





                assert!(d["steps"]["kernel"].as_u64().unwrap() < 100_000, "{d}");
                errors.push((name, clause.split_whitespace().next().unwrap_or("")));
                let at = e["span"]["bytes"][0].as_u64().expect("a place") as usize;
                let clause = m.text[..at].rsplit(['\n', ';']).next().unwrap();
                let name = d["name"].as_str().expect("a name");
            "{}",
            ("at-a-list", "at-a-list"),
            ("at-an-option", "at-an-option"),
            ("doubles", "put-get"),
            ("forgets", "get-put"),
            ("loses", "get-put"),
            ("loses", "put-get"),
            ("swaps", "get-map"),
            (declarations.len(), &errors[..]),
            (m.declarations, m.errors),
            .arg("report")
            .arg(dir.join(format!("src/{}.antt", m.name)))
            .env("ANTT_CACHE_DIR", dir.join("cache"))
            .expect("antt runs");
            .output()
            // (1.8 M steps where the type holds whole formers)
            assert_eq!(d["status"] == "admitted", its.is_empty(), "{d}");
            for e in its {
            if d["name"] == "two-spellings" {
            let its = d["errors"].as_array().expect("errors");
            m.name
            serde_json::from_slice(&out.stdout).expect("a report is JSON");
            }
            }
        );
        .canonicalize()
        .collect();
        .join("../..")
        .map(|m| format!("mod {}\n", m.name))
        .unwrap();
        // (one cache for them all: the library's modules are elaborated once)
        ],
        assert_eq!(
        declarations: 11,
        declarations: 12,
        declarations: 31,
        declarations: 34,
        declarations: 41,
        declarations: 7,
        errors: &[
        errors: &[("at-a-variable", "at-a-variable")],
        errors: &[],
        errors: &[],
        errors: &[],
        errors: &[],
        for d in declarations {
        let declarations = report["declarations"].as_array().expect("declarations");
        let mut errors = Vec::new();
        let out = Command::new(common::antt_program())
        let report: serde_json::Value =
        name: "Controls",
        name: "MuUses",
        name: "Opens",
        name: "Sealed",
        name: "SortedUses",
        name: "Uses",
        PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(format!("formers-{}", std::process::id()));
        r#"{{ "name": "scratch", "mounts": {{ "std": "{}" }} }}"#,
        root.join("lib").display(),
        std::fs::write(dir.join(format!("src/{}.antt", m.name)), m.text).unwrap();
        text: include_str!("formers/Controls.antt"),
        text: include_str!("formers/MuUses.antt"),
        text: include_str!("formers/Opens.antt"),
        text: include_str!("formers/Sealed.antt"),
        text: include_str!("formers/SortedUses.antt"),
        text: include_str!("formers/Uses.antt"),
        }
    );
    // a project of its own beside the library
    /// each error: its declaration, and the first word of the clause or record field in which it stands
    declarations: usize,
    errors: &'static [(&'static str, &'static str)],
    for m in &MODULES {
    for m in &MODULES {
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let dir =
    let mods: String = (MODULES.iter())
    let project = format!(
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
    Module {
    Module {
    Module {
    Module {
    Module {
    Module {
    name: &'static str,
    std::fs::create_dir_all(dir.join("src")).unwrap();
    std::fs::write(dir.join("antt-project.json"), project).unwrap();
    std::fs::write(dir.join("src/Lib.antt"), mods).unwrap();
    text: &'static str,
    }
    }
    },
    },
    },
    },
    },
    },
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `std.Former`, `Mu` and `Sorted`, and what `std` lets a client unfold, seen from another library: through the built binary, over the real `lib`. The texts are the
//! files of `tests/formers/`.
/// A module of the scratch library, and what `antt report` is to say of it.
];
const MODULES: [Module; 6] = [
fn nested_types_are_built_on_formers_and_the_controls_are_refused() {
mod common;
struct Module {
use std::path::{Path, PathBuf};
use std::process::Command;
}
}
