// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `antt print X.decls.oantt` lists a record pack (antt-elab's `records`): its header lines as
//! written, then one line per record; a damaged pack is refused with exit 2.

mod common;

use antt_elab::records::{ItemBlob, Pack, Read, ReadKind, Record, RecordKey, ReportJson, Rows};
use std::process::Command;

#[test]
fn antt_print_lists_a_record_pack_and_refuses_a_damaged_one() {
    let dir = std::env::temp_dir().join(format!("antt-print-records-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join("Core.Path.decls.oantt");
    let mut pack = Pack::empty("Core.Path", "std");
    pack.put(Record {
        key: RecordKey([7; 32]),
        reads: [Read {
            kind: ReadKind::Body,
            name: "Core.Path.refl".into(),
            hash: antt_text::hash::Digest([1; 32]),
        }]
        .into(),
        items: ItemBlob(b"ATB2\x00".to_vec()),
        rows: Rows(serde_json::json!({"globals": [], "exports": [], "derived": []})),
        report: ReportJson(serde_json::json!({"name": "sym", "status": "admitted"})),
        last_hit: 0,
    });
    pack.save(&path).unwrap();
    let out = Command::new(common::antt_program())
        .arg("print")
        .arg(&path)
        .output()
        .expect("antt runs");
    let text = String::from_utf8_lossy(&out.stdout).into_owned();
