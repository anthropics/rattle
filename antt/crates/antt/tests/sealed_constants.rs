











                    !read || !assumed.is_empty(),
                    "{name}: {} reads {:?}",
                    .any(|b| **b == *g.def(*d).expect("admitted").name);
                    .bodies
                    .iter()
                    timing.bodies
                    timing.name,
                );
                .expect("a file")
                .expect("both are admitted");
                .file_name()
                .into_owned();
                .load(&mentions(opaque, 300))
                .to_string_lossy()
                _ => u,
                across += usize::from(read);
                assert!(
                behind_a_seal.push((held, face));
                depth += i32::from(*t == Tok::RBrack) - i32::from(*t == Tok::LBrack);
                depth == 0
                let mut face = BTreeSet::new();
                let read = timing
                let row = session.timings().iter().find(|t| t.name == name);
                row.expect("an item of the text").steps
                shut += usize::from(!face.is_disjoint(&mentioned) && assumed.is_empty());
                symbols(g, psi, false, &mut face);
                symbols(g, psi, false, out);
                symbols(g, t, false, &mut mentioned);
                symbols(g, t, true, &mut assumed);
                Tm::App(f, _) => f,
                unreachable!("the shape rule")
            !unsealed.contains('Υ') && !unsealed.contains("sealed"),
            "a Sub as written"
            "{name}"
            "{name}: {report:?}"
            "{name}: {report:?}"
            "{name}:\n{unsealed}"
            (decl[open..].iter().position(|(t, _)| *t == Tok::MapsTo)).expect("a face") + open;
            (name, std::fs::read_to_string(&p).expect("a text"))
            (of("nested"), of("same"))
            .expect("the bracket is opened");
            .rposition(|(t, _)| {
            antt_elab::session::kernel::is_clean(&report),
            antt_elab::session::kernel::is_clean(&report),
            continue;
            decl.last().map(|(t, _)| t),
            for (d, face) in &behind_a_seal {
            for t in [Some(def.ty), def.body.term()].into_iter().flatten() {
            from = pair[1].1.end;
            if let (DefBody::Sealed, Tm::SubTy(_, psi, _)) = (def.body, ts.get(def.ty)) {
            if let Tm::Def(held, _) = g.terms().get(held) {
            let (mut assumed, mut mentioned) = (BTreeSet::new(), BTreeSet::new());
            let def = g.def(c).expect("admitted");
            let def = g.def(id).expect("an admitted item");
            let held = match g.terms().get(u) {
            let Item::Def(id) = timing.item else { continue };
            let mut session = core_session(stack);
            let name = p
            let of = |name: &str| {
            let Tm::SubTy(_, psi, u) = g.terms().get(d.ty) else {
            open.items().len() + declared.len(),
            out += &text[from..pair[0].1.start];
            out.push('⊤');
            printed.lines().partition(|l| l.starts_with("symbol "));
            sealed.items().len(),
            session
            Some(&Tok::RBrack),
            }
            }
            }
            }
            })
            };
            };
            };
         same : Path ℕ ({chain}) ({chain})\nsame = ⟨_⟩ {chain}\n"
         sealed f : Sub (ℕ → ℕ) [Υ υf ↦ δf]\n\nnested : ℕ\nnested = {chain}\n\n\
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nsymbol υf\n\nδf : ℕ → ℕ\nδf = λ n. suc n\n\n\
        "no item ever read a body behind a seal: the test saw nothing"
        "no item mentioned a sealed constant and assumed nothing"
        );
        );
        );
        );
        );
        .collect();
        .expect("the area's folder")
        .filter(|p| p.extension().is_some_and(|e| e == "antt"))
        .map(|e| e.expect("an entry").path())
        .map(|p| {
        // (a declaration of a symbol is printed on a line of its own)
        // (each with the symbols of that constant's face)
        // (the first `Sub` is the declared type's own: level parameters hold none)
        // the bracket that the last one closes, and the first ↦ in it: ψ holds neither
        _ => (ts.children(t).into_iter()).for_each(|c| symbols(g, c, assumed_only, out)),
        across > 0,
        assert!(
        assert!(
        assert!(
        assert_eq!(
        assert_eq!(
        assert_eq!(decl[sub - 1].0, Tok::Colon, "a Sub as written");
        assert_eq!(open, shut, "typed");
        assert_eq!(open_same, shut_same, "typed and compared");
        assert_eq!(seals_in(open.globals()), 0, "{name}");
        for d in defs.filter(|d| d.body == DefBody::Sealed) {
        for timing in session.timings() {
        from = end.end;
        if *tok != Tok::KwSealed {
        if pair[0].0 == Tok::KwSym {
        let ((open, open_same), (shut, shut_same)) = (steps(false), steps(true));
        let (declared, kept): (Vec<&str>, Vec<&str>) =
        let (name, end) = (decl[0].1, decl[len - 1].1);
        let arrow =
        let decl = &rest[..len];
        let defs = g.defs().iter().flatten();
        let g = session.globals();
        let len = (rest.iter().position(|(_, s)| starts_a_line(s.start))).unwrap_or(rest.len());
        let mut behind_a_seal: Vec<(DefId, BTreeSet<DefId>)> = Vec::new();
        let mut depth = 0;
        let open = (decl.iter())
        let open = loaded(&name, &unsealed);
        let printed = printed.expect("printed");
        let printed = sealed.print_all(antt_terms::StackBudget::UNLIMITED);
        let report = open.globals().trust_report();
        let report = sealed.globals().trust_report();
        let rest = &tokens[k + 1..];
        let sealed = loaded(&name, &text);
        let session = loaded(&name, &text);
        let steps = |opaque: bool| {
        let sub = (decl.iter().position(|(t, _)| *t == Tok::KwSub)).expect("a Sub as written");
        let u = text[decl[arrow].1.end..end.start].trim();
        let unsealed = seals_read_as_definitions(&symbols_read_as_true(&kept.join("\n")));
        out += &format!("\n{} = {u}", &text[name.start..name.end]);
        out += &text[from..span.start];
        out += &text[name.start..decl[sub].1.start];
        out += text[decl[sub].1.end..decl[open].1.start].trim();
        panic!("{name}: {e}\n{text}");
        seals += seals_in(sealed.globals());
        shut > 0,
        Tm::CofSym(d) => drop(out.insert(d)),
        Tm::Def(c, _) if !assumed_only => {
        }
        }
        }
        }
        }
        })
        };
    )
    );
    );
    all
    all.sort();
    antt_terms::with_large_stack(|stack| {
    assert!(
    assert!(
    assert!(all.len() >= 10, "only {} fixtures", all.len());
    assert!(seals >= 10, "only {seals} sealed constants were unsealed");
    defs.filter(|d| d.body == DefBody::Sealed).count()
    for (k, (tok, span)) in tokens.iter().enumerate() {
    for (name, text) in fixtures() {
    for (name, text) in fixtures() {
    for pair in tokens.windows(2) {
    format!(
    if let Err(e) = session.load(text) {
    let (mut across, mut shut) = (0, 0);
    let (mut out, mut from) = (String::new(), 0);
    let (mut out, mut from) = (String::new(), 0);
    let chain = (0..n).fold(String::from("zero"), |inner, _| format!("{f} ({inner})"));
    let defs = g.defs().iter().flatten();
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../fixtures/accept/sealed");
    let f = if opaque { "f" } else { "δf" };
    let mut all: Vec<(String, String)> = std::fs::read_dir(dir)
    let mut seals = 0;
    let mut session = core_session(antt_terms::StackBudget::UNLIMITED);
    let starts_a_line = |at: usize| at == 0 || text.as_bytes()[at - 1] == b'\n';
    let tokens = lex(text, 0, text.len()).expect("printed text is lexed");
    let tokens = lex(text, 0, text.len()).expect("printed text is lexed");
    let ts = g.terms();
    match ts.get(t) {
    out + &text[from..]
    out + &text[from..]
    session
    }
    }
    }
    }
    }
    }
    });
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `normal_forms_recheck.rs`: a definition's normal form, taken under the hypotheses that its own λs assume and
//! accept fixture of the area `sealed`. (Subject reduction is asked of them, as of every accept fixture, by
//! Sealed constants and proposition symbols (`docs/kernel/sealed.md`): what is argued there, asked of every
//! under no other, is admitted again at its declared type.)
/// `d` at all. An item that named it outright could unfold it: it is an ordinary definition.)
/// `n` mentions of one function, nested: of an opaque `f`, or of the definition that holds its body.
/// `text` with `⊤` for every `Υ c`.
/// `text` with every `sealed f {ᾱ} : Sub A [ψ ↦ u]` turned into `f {ᾱ} : A` and `f = u`. No other text is touched: a
/// arguments (`sealed.md`, "A reference to a sealed constant"; compare the
/// constants. So an edit to that body does not move the item's verdict. (In these fixtures such an item does not name
/// definition `f : A = u` for every sealed constant, what was admitted is admitted, and by ordinary definitions alone.
/// Every accept fixture of the area: its file name and its text.
/// form that wrote the `out_s` out: five times as much).
/// How many sealed constants the session holds.
/// latter are left out.
/// No body is read across a seal. Say that `d` stands behind a seal if some sealed constant's term is `d` or `d *`.
/// reference to `f` has the type `A` before and after.
/// The check of an item that assumes no symbol at all reads the body of no such `d`, though it mentions the sealed
/// The symbols in `t`, and those in the face of each sealed constant that it mentions. With `assumed_only`, the
/// Unsealing (`sealed.md`, "Nothing is assumed"): with the symbols' declarations left out, `⊤` for every symbol and the
/// What a mention of an opaque definition costs the kernel: what a mention of a transparent one costs, to the step,
/// where nothing looks through either. The term carries nothing, and nothing is checked at a mention but the level
fn a_mention_of_an_opaque_definition_costs_what_a_mention_of_a_transparent_one_costs() {
fn an_item_that_assumes_no_symbol_reads_no_body_behind_a_seal() {
fn every_fixture_is_admitted_unsealed() {
fn fixtures() -> Vec<(String, String)> {
fn loaded(name: &str, text: &str) -> Session {
fn mentions(opaque: bool, n: usize) -> String {
fn seals_in(g: &Globals) -> usize {
fn seals_read_as_definitions(text: &str) -> String {
fn symbols(g: &Globals, t: TmId, assumed_only: bool, out: &mut BTreeSet<DefId>) {
fn symbols_read_as_true(text: &str) -> String {
use antt_elab::session::kernel::core_session;
use antt_terms::globals::{DefBody, Globals};
use antt_terms::syntax::{DefId, Tm, TmId};
use antt_text::lexer::{Tok, lex};
use antt_text::{Item, Session};
use std::collections::BTreeSet;
use std::path::Path;
}
}
}
}
}
}
}
}
}
}
