



            .any(|l| l.starts_with("  body ") && l.contains("Core.Path.refl ")),
            .any(|l| l.starts_with("record 0707070707070707") && l.ends_with("reads: 1")),
            hash: antt_text::hash::Digest([1; 32]),
            kind: ReadKind::Body,
            name: "Core.Path.refl".into(),
        "{text}"
        "{text}"
        "{}",
        "{}",
        .arg("print")
        .arg("print")
        .arg(&path)
        .arg(&path)
        .expect("antt runs");
        .expect("antt runs");
        .into(),
        .output()
        .output()
        items: ItemBlob(b"ATB2\x00".to_vec()),
        key: RecordKey([7; 32]),
        last_hit: 0,
        out.status.code(),
        reads: [Read {
        report: ReportJson(serde_json::json!({"name": "sym", "status": "admitted"})),
        rows: Rows(serde_json::json!({"globals": [], "exports": [], "derived": []})),
        Some(0),
        String::from_utf8_lossy(&out.stderr)
        String::from_utf8_lossy(&out.stderr)
        String::from_utf8_lossy(&out.stderr).contains("digest"),
        text.lines()
        text.lines()
        }]
    );
    );
    );
    );
    // one byte flipped: refused, saying why
    assert!(
    assert!(
    assert!(
    assert!(text.contains("--@ generation 1\n"), "{text}");
    assert!(text.contains("--@ module Core.Path\n"), "{text}");
    assert!(text.starts_with("--@ antt-records "), "{text}");
    assert_eq!(
    assert_eq!(out.status.code(), Some(2));
    bytes[last] ^= 0xff;
    common::write(&path, &bytes).unwrap();
    let _ = std::fs::remove_dir_all(&dir);
    let dir = std::env::temp_dir().join(format!("antt-print-records-{}", std::process::id()));
    let last = bytes.len() - 1;
    let mut bytes = std::fs::read(&path).unwrap();
    let mut pack = Pack::empty("Core.Path", "std");
    let out = Command::new(common::antt_program())
    let out = Command::new(common::antt_program())
    let path = dir.join("Core.Path.decls.oantt");
    let text = String::from_utf8_lossy(&out.stdout).into_owned();
    pack.put(Record {
    pack.save(&path).unwrap();
    std::fs::create_dir_all(&dir).unwrap();
    });
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `antt print X.decls.oantt` lists a record pack (antt-elab's `records`): its header lines as
//! written, then one line per record; a damaged pack is refused with exit 2.
fn antt_print_lists_a_record_pack_and_refuses_a_damaged_one() {
mod common;
use antt_elab::records::{ItemBlob, Pack, Read, ReadKind, Record, RecordKey, ReportJson, Rows};
use std::process::Command;
}
