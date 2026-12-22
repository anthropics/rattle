





                &not_admitted[..]
                (whole.rsplit('.').next().unwrap(), kind)
                declarations.len(),
                let kind = d["errors"][0]["kind"].as_str().unwrap_or("no error");
                let whole = d["name"].as_str().expect("a name");
                report["stopped"]["kind"].as_str(),
            "{}",
            (
            (m.stopped, m.declarations, m.not_admitted),
            ),
            .arg("report")
            .arg(dir.join(format!("src/{}.antt", m.name)))
            .collect();
            .env("ANTT_CACHE_DIR", dir.join("cache"))
            .expect("antt runs");
            .filter(|d| d["status"] != "admitted")
            .map(|d| {
            .output()
            m.name
            serde_json::from_slice(&out.stdout).expect("a report is JSON");
            })
        );
        .canonicalize()
        .collect();
        .join("../..")
        .map(|m| format!("mod {}\n", m.name))
        .unwrap();
        // (one cache for them all: the library's modules are elaborated once)
        assert_eq!(
        declarations: 0,
        declarations: 1,
        declarations: 1,
        declarations: 1,
        declarations: 15,
        declarations: 19,
        declarations: 2,
        declarations: 2,
        declarations: 2,
        declarations: 39,
        let declarations = report["declarations"].as_array().expect("declarations");
        let not_admitted: Vec<(&str, &str)> = (declarations.iter())
        let out = Command::new(common::antt_program())
        let report: serde_json::Value =
        name: "Held",
        name: "Indexed",
        name: "LooksInside",
        name: "NamesTheConstruction",
        name: "OneSquareTwice",
        name: "OutHoldIsNoRefl",
        name: "Stream",
        name: "WrongChild",
        name: "WrongStop",
        name: "WrongSystem",
        not_admitted: &[("one-sided", "TypeMismatch")],
        not_admitted: &[("out-hold-refl", "TypeMismatch")],
        not_admitted: &[("unfolds", "Scope"), ("reads", "ExpectedRecord")],
        not_admitted: &[("wrong", "TypeMismatch")],
        not_admitted: &[("wrong", "TypeMismatch")],
        not_admitted: &[("wrong-child", "TypeMismatch")],
        not_admitted: &[],
        not_admitted: &[],
        not_admitted: &[],
        not_admitted: &[],
        PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(format!("m-types-{}", std::process::id()));
        r#"{{ "name": "scratch", "mounts": {{ "std": "{}" }} }}"#,
        root.join("lib").display(),
        std::fs::write(dir.join(format!("src/{}.antt", m.name)), m.text).unwrap();
        stopped: None,
        stopped: None,
        stopped: None,
        stopped: None,
        stopped: None,
        stopped: None,
        stopped: None,
        stopped: None,
        stopped: None,
        stopped: Some("Scope"),
        text: include_str!("m_types/Held.antt"),
        text: include_str!("m_types/Indexed.antt"),
        text: include_str!("m_types/LooksInside.antt"),
        text: include_str!("m_types/NamesTheConstruction.antt"),
        text: include_str!("m_types/OneSquareTwice.antt"),
        text: include_str!("m_types/OutHoldIsNoRefl.antt"),
        text: include_str!("m_types/Stream.antt"),
        text: include_str!("m_types/WrongChild.antt"),
        text: include_str!("m_types/WrongStop.antt"),
        text: include_str!("m_types/WrongSystem.antt"),
    );
    // a project of its own beside the library
    /// each declaration that is not admitted, with its first error's kind
    /// the kind of the refusal that ends the file before any declaration is read, if one does
    declarations: usize,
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
    Module {
    Module {
    Module {
    Module {
    name: &'static str,
    not_admitted: &'static [(&'static str, &'static str)],
    std::fs::create_dir_all(dir.join("src")).unwrap();
    std::fs::write(dir.join("antt-project.json"), project).unwrap();
    std::fs::write(dir.join("src/Lib.antt"), mods).unwrap();
    stopped: Option<&'static str>,
    text: &'static str,
    }
    }
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `lib`. A client has its operations and lemmas, and cannot unfold the construction. The texts are the files of
//! `std.M`, the M-type of a container, seen from another library: through the built binary, over the real
//! `tests/m_types/`. (They are no fixture library: the oracles that run over `fixtures/surface/libraries/` copy each tree by itself.)
/// A module of the scratch library, and what `antt report` is to say of it.
/// Three clients that are admitted by the interface alone, then seven texts that are refused; each file's first lines say what it shows.
];
const MODULES: [Module; 10] = [
fn clients_go_by_the_interface_alone_and_the_controls_are_refused() {
mod common;
struct Module {
use std::path::{Path, PathBuf};
use std::process::Command;
}
}
