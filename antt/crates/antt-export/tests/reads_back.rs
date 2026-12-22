






                    .eq(axioms.iter().map(|n| &**n)),
                    .iter()
                    .map(|n| n.as_str())
                    .print_all(antt_terms::StackBudget::UNLIMITED)
                    .unwrap(),
                && assumed
                && read.admissions.iter().all(|&a| a == 1 || a == 2)
                &stored
                other.push(format!("{path}: {name}"));
            "printed and read again, these are other items: {other:?}"
            "the standard library is admitted in full"
            "{path}"
            "{path}"
            (&again.names, &again.kinds),
            (&stored.names, &stored.kinds),
            )
            .collect()
            .collect();
            .collect();
            .filter(|(_, admission)| **admission != 1)
            .filter(|(name, item)| again[*name] != **item)
            .load(
            .load(&text)
            .map(|(name, ((kind, admission), trees))| (name, (kind, admission, trees)))
            .map(|(name, _)| name)
            .map(|(name, _)| name)
            .unwrap_or_else(|_| panic!("{path}: see above"));
            .unwrap_or_else(|e| panic!("the print is refused: {e}"));
            .unwrap_or_else(|e| panic!("{path}: the print is refused: {e}"));
            antt_export::stream::root(ts, &g, t, &mut out);
            assert_eq!(is, more == 3, "by {more}");
            checked.accepted(),
            common::reader::read_as_trees(&file, "a build", "a test")
            if was != is {
            let file = common::written(s.globals());
            let is = common::reader::is_put_under(&term, &shifted, more);
            let mut out = Vec::new();
            other.is_empty(),
            out
            read.clean == axioms.is_empty()
            roots += was.len();
            }
        "printed and read again, these are other trees:\n{}",
        "{items} items, {nodes} nodes, {back} back-references"
        (read.names.into_iter().zip(rest))
        );
        );
        );
        );
        // (every item was checked, but for a text's axioms, which are assumed; then the session is not clean)
        again
        again
        assert!(
        assert!(
        assert!(
        assert!(stored.len() > 1500, "only {} items", stored.len());
        assert_eq!(
        assert_eq!(names(&stored), names(&again));
        back += read.back_references;
        for ((name, was), is) in stored.names.iter().zip(&stored.trees).zip(&again.trees) {
        for more in 0..6 {
        items += read.names.len();
        items > 5000 && nodes > 100_000 && back > 10_000,
        let (stored, again) = (by_name(g), by_name(again.globals()));
        let (stored, again) = (read(&stored), read(&again));
        let (term, shifted) = (stream(t), stream(ts.shift(t, 0, 3)));
        let all: Vec<_> = g.item_refs().filter(|item| !built_in(item)).collect();
        let assumed: Vec<&String> = (read.names.iter().zip(&read.admissions))
        let axioms = g.trust_report().assumed;
        let built_in = |item: &ItemRef| matches!(*item, ItemRef::Def(d) if g.is_prelude(d));
        let checked = check_library(&project, 0, CheckOptions::on(stack)).expect("checked");
        let file = common::written(&g);
        let file = common::written(g);
        let g = &checked.globals;
        let in_order = after_all_that_they_rest_on(g, &on_top);
        let mentioned: Set<_> = (all.iter().flat_map(|it| g.mentions_of(*it)).copied()).collect();
        let mut again = core_session(antt_terms::StackBudget::UNLIMITED);
        let mut again = core_session(stack);
        let names = |items: &Items| items.keys().cloned().collect::<Vec<_>>();
        let on_top: Vec<_> = (all.iter().copied().filter(|it| !mentioned.contains(it))).collect();
        let other: Vec<&String> = (stored.iter())
        let project = antt_elab::project::Project::read(&file).expect("the project file");
        let read = common::reader::read_as_trees(&file, "a build", "a test");
        let read = std::panic::catch_unwind(|| common::reader::read(&file, "a build", "a test"))
        let read = |s: &antt_text::Session| {
        let rest = (read.kinds.into_iter().zip(read.admissions)).zip(read.trees);
        let stream = |t| {
        let text = print_items(g, &in_order, stack).expect("it is printed");
        nodes += read.nodes;
        other.is_empty(),
        other.join("\n")
        use antt_terms::globals::ItemRef;
        }
        }
        };
        };
    );
    );
    // (so that the test cannot come to hold nothing)
    // v0 (λ. v0 v1): one node, v0, free outside the λ and bound inside it
    // {a : v0; b : v0; c : v2}: the second field's v0 is the first field, the third's v2 is free
    antt_terms::with_large_stack(move |stack| {
    assert!(
    assert!(
    assert!(roots > 10_000, "only {roots} roots");
    for (path, g) in common::sessions() {
    for (path, stored) in common::loaded() {
    for t in [shared, ts.add(Tm::RecTy(fields)), ts.add(Tm::Pi(x, v0, v1))] {
    let (mut items, mut nodes, mut back) = (0, 0, 0);
    let (mut roots, mut other) = (0, Vec::new());
    let (v0, v1, x) = (ts.add(Tm::Var(Ix(0))), ts.add(Tm::Var(Ix(1))), ts.name("x"));
    let by_name = |g: &antt_terms::Globals| -> Items {
    let fields = ts.fields(&[(ts.name("a"), v0), (ts.name("b"), v0), (ts.name("c"), v2)]);
    let file = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lib/antt-project.json");
    let g = antt_terms::Globals::on(antt_terms::StackBudget::UNLIMITED);
    let shared = ts.add(Tm::App(v0, ts.add(Tm::Lam(x, ts.add(Tm::App(v0, v1))))));
    let ts = g.terms();
    let v2 = ts.add(Tm::Var(Ix(2)));
    type Items = std::collections::BTreeMap<String, (u8, u8, Vec<Vec<u8>>)>;
    use antt_elab::session::{CheckOptions, check_library};
    use antt_terms::syntax::{Ix, Tm};
    use antt_text::session::{after_all_that_they_rest_on, print_items};
    use std::collections::BTreeSet as Set;
    }
    }
    }
    });
    };
#[test]
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `docs/export-format.md` (`common/reader.rs`), which shares no code with the writer.
//! The file of every accept fixture's session, taken to pieces by a reader written from
///
///
///
/// (`antt_text::session::print_items` of all that the kernel holds but the built-ins, each item after what it mentions) reads back as what is
/// `common/reader.rs` lists at its head.
/// Every byte of the file is one that the format's description accounts for; each message hashes to
/// it has passed.
/// not compared: the stream has no names, a text no sharing.)
/// or if a name, a mention, a count or a scope beside the messages is not the messages'.
/// path constructor's `sort_tm` to its hashed type, is the kernel's own shift: a variable bound inside
/// same items in the same order, and every root of each the same TREE. (Binder names and sharing are
/// stored: the same items under the same names, of the same kinds and admitted the same way, and every root of each the same TREE.
/// the digest before it; and what no digest covers agrees with what one does, as far as
/// The reader's comparison of a term with the same term under further variables, by which it holds a
/// The same of a session that the ELABORATOR made: the standard library, `lib/src`, from source. What `antt print --standalone` writes of it
/// the term stays, a free one moves.
/// This fails if the printer spells a term by a shorter form that reads back as another term.
/// This fails if the reader takes a bound variable for a free one, or loses count of the binders
/// This fails if the writer and the description part ways anywhere, if a stream cannot be delimited,
/// What `antt print` writes of a core session (`Session::print_all`) reads back as what is stored: the
fn a_printed_library_reads_back_as_the_same_trees() {
fn a_printed_session_reads_back_as_the_same_trees() {
fn a_reader_written_from_the_description_takes_every_file_to_pieces() {
fn a_term_put_under_further_variables_is_the_kernels_shift_of_it() {
mod common;
use antt_elab::session::kernel::core_session;
}
}
}
}
