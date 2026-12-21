// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Sealed constants and proposition symbols (`docs/kernel/sealed.md`): what is argued there, asked of every
//! accept fixture of the area `sealed`. (Subject reduction is asked of them, as of every accept fixture, by
//! `normal_forms_recheck.rs`: a definition's normal form, taken under the hypotheses that its own λs assume and
//! under no other, is admitted again at its declared type.)

use antt_elab::session::kernel::core_session;
use antt_terms::globals::{DefBody, Globals};
use antt_terms::syntax::{DefId, Tm, TmId};
use antt_text::lexer::{Tok, lex};
use antt_text::{Item, Session};
use std::collections::BTreeSet;
use std::path::Path;

/// Every accept fixture of the area: its file name and its text.
fn fixtures() -> Vec<(String, String)> {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../fixtures/accept/sealed");
    let mut all: Vec<(String, String)> = std::fs::read_dir(dir)
        .expect("the area's folder")
        .map(|e| e.expect("an entry").path())
        .filter(|p| p.extension().is_some_and(|e| e == "antt"))
        .map(|p| {
            let name = p
                .file_name()
                .expect("a file")
                .to_string_lossy()
                .into_owned();
            (name, std::fs::read_to_string(&p).expect("a text"))
        })
        .collect();
    all.sort();
    assert!(all.len() >= 10, "only {} fixtures", all.len());
    all
}

fn loaded(name: &str, text: &str) -> Session {
    let mut session = core_session(antt_terms::StackBudget::UNLIMITED);
    if let Err(e) = session.load(text) {
        panic!("{name}: {e}\n{text}");
    }
    session
}

/// How many sealed constants the session holds.
fn seals_in(g: &Globals) -> usize {
    let defs = g.defs().iter().flatten();
    defs.filter(|d| d.body == DefBody::Sealed).count()
}

/// `text` with `⊤` for every `Υ c`.
fn symbols_read_as_true(text: &str) -> String {
    let tokens = lex(text, 0, text.len()).expect("printed text is lexed");
    let (mut out, mut from) = (String::new(), 0);
    for pair in tokens.windows(2) {
        if pair[0].0 == Tok::KwSym {
            out += &text[from..pair[0].1.start];
            out.push('⊤');
            from = pair[1].1.end;
        }
    }
    out + &text[from..]
}

/// `text` with every `sealed f {ᾱ} : Sub A [ψ ↦ u]` turned into `f {ᾱ} : A` and `f = u`. No other text is touched: a
/// reference to `f` has the type `A` before and after.
fn seals_read_as_definitions(text: &str) -> String {
    let tokens = lex(text, 0, text.len()).expect("printed text is lexed");
    let starts_a_line = |at: usize| at == 0 || text.as_bytes()[at - 1] == b'\n';
    let (mut out, mut from) = (String::new(), 0);
    for (k, (tok, span)) in tokens.iter().enumerate() {
        if *tok != Tok::KwSealed {
            continue;
        }
        let rest = &tokens[k + 1..];
        let len = (rest.iter().position(|(_, s)| starts_a_line(s.start))).unwrap_or(rest.len());
        let decl = &rest[..len];
        assert_eq!(
            decl.last().map(|(t, _)| t),
            Some(&Tok::RBrack),
            "a Sub as written"
        );
        // the bracket that the last one closes, and the first ↦ in it: ψ holds neither
        let mut depth = 0;
        let open = (decl.iter())
            .rposition(|(t, _)| {
                depth += i32::from(*t == Tok::RBrack) - i32::from(*t == Tok::LBrack);
                depth == 0
            })
            .expect("the bracket is opened");
        let arrow =
            (decl[open..].iter().position(|(t, _)| *t == Tok::MapsTo)).expect("a face") + open;
        // (the first `Sub` is the declared type's own: level parameters hold none)
        let sub = (decl.iter().position(|(t, _)| *t == Tok::KwSub)).expect("a Sub as written");
        assert_eq!(decl[sub - 1].0, Tok::Colon, "a Sub as written");
        let (name, end) = (decl[0].1, decl[len - 1].1);
        out += &text[from..span.start];
        out += &text[name.start..decl[sub].1.start];
        out += text[decl[sub].1.end..decl[open].1.start].trim();
        let u = text[decl[arrow].1.end..end.start].trim();
        out += &format!("\n{} = {u}", &text[name.start..name.end]);
        from = end.end;
    }
    out + &text[from..]
}

/// Unsealing (`sealed.md`, "Nothing is assumed"): with the symbols' declarations left out, `⊤` for every symbol and the
/// definition `f : A = u` for every sealed constant, what was admitted is admitted, and by ordinary definitions alone.
#[test]
fn every_fixture_is_admitted_unsealed() {
    let mut seals = 0;
    for (name, text) in fixtures() {
        let sealed = loaded(&name, &text);
        let report = sealed.globals().trust_report();
        assert!(
            antt_elab::session::kernel::is_clean(&report),
            "{name}: {report:?}"
        );
        seals += seals_in(sealed.globals());
        let printed = sealed.print_all(antt_terms::StackBudget::UNLIMITED);
        let printed = printed.expect("printed");
        // (a declaration of a symbol is printed on a line of its own)
        let (declared, kept): (Vec<&str>, Vec<&str>) =
            printed.lines().partition(|l| l.starts_with("symbol "));
        let unsealed = seals_read_as_definitions(&symbols_read_as_true(&kept.join("\n")));
        assert!(
            !unsealed.contains('Υ') && !unsealed.contains("sealed"),
            "{name}:\n{unsealed}"
