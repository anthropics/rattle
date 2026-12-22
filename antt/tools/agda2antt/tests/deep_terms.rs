


         (end 4)\n"
         (entry [\"Deep.big\" 8 1] (type (def {nat})) (function (clause (tel) (pats) {big})) (fixity non unrelated) (principal -))\n\
         (entry {nat} (type (sort (slit 0))) (data 0 {zero} {suc}) (fixity non unrelated))\n\
         (entry {suc} (type (pi vrw \"_\" (def {nat}) (def {nat}))) (data-cons {nat} w) (fixity non unrelated))\n\
         (entry {zero} (type (def {nat})) (data-cons {nat} w) (fixity non unrelated))\n\
        "(begin)\n\
        "))".repeat(DEPTH)
        "one more in the data declaration"
        "{}(con {zero}){}",
        .arg("--out")
        .arg("--work")
        .arg(dir.join("deep.agda-lib"))
        .arg(dir.join("Deep.dump"))
        .arg(dir.join("src"))
        .arg(dir.join("work"))
        .args(["emit", "--agda", "/nonexistent/agda", "--library"])
        .output()
        .unwrap();
        DEPTH + 1,
        format!("(con {suc} (arg vrw ").repeat(DEPTH),
        r#"["Deep.ℕ" 2 1]"#,
        r#"["Deep.ℕ.suc" 6 1]"#,
        r#"["Deep.ℕ.zero" 4 1]"#,
        text.matches("suc").count(),
    );
    );
    );
    );
    // (and the antt library's name in the project file beside the output folder)
    // (the converter finds a name's module by that module's source file)
    assert!(out.status.success(), "{:?}\n{stderr}", out.status);
    assert_eq!(
    const DEPTH: usize = 20_000;
    let (nat, zero, suc) = (
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let big = format!(
    let dir = std::env::temp_dir().join(format!("agda2antt-deep-{}", std::process::id()));
    let dump = format!(
    let out = Command::new(env!("CARGO_BIN_EXE_agda2antt"))
    let project = r#"{"name": "deep"}"#;
    let stderr = String::from_utf8_lossy(&out.stderr);
    let text = std::fs::read_to_string(dir.join("src/Deep.antt")).unwrap();
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("antt-project.json"), project).unwrap();
    std::fs::write(dir.join("Deep.agda"), "").unwrap();
    std::fs::write(dir.join("deep.agda-lib"), "name: deep\ninclude: .\n").unwrap();
    std::fs::write(dir.join("Deep.dump"), dump).unwrap();
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A value written out in constructors is nested as deep as it is long, and the converter recurses
//! as deep as a term is nested. This runs the built program, since the room is made in `main`.
/// "has overflowed its stack".
/// 'big = suc (suc … zero)', twenty thousand deep: on the main thread's 8 MiB the program ended with
fn a_numeral_twenty_thousand_deep_is_emitted() {
use std::process::Command;
}
