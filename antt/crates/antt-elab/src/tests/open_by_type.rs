// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `open t use …`: the type of the value says which fields the names are.

use super::modules::{Tree, refused_in, run_as};
use crate::elab::error::ElabError;
use crate::session::{CheckOptions, NoModules, Status, check_with};

const LIB: (&str, &str) = ("antt-project.json", r#"{"name":"lib"}"#);

/// Two records with one operator, under these fixities.
fn records(left: &str, right: &str) -> String {
    format!(
        "pub data N : Type 0 where\n  z : N\n\n\
         pub record Left : Type 0 where\n  {left} 7 ◌∙◌\n  pub ◌∙◌ : N → N → N\n  hidden : N\n\n\
         pub record Right : Type 0 where\n  {right} 7 ◌∙◌\n  pub ◌∙◌ : N → N → N\n"
    )
}

/// A type that stands for `record`, a record that holds a value of it, and a function.
fn values(record: &str) -> String {
    format!(
        "from lib.R use {record}\n\nabbrev pub Ops : Type 0\nOps = {record}\n\n\
         pub record Box : Type 0 where\n  pub ops : Ops\n\npub same : Box → Box\nsame b = b\n"
    )
}

/// A text that names neither record. Each statement holds only if the operator groups to the left.
fn reader(line: &str) -> String {
    format!(
        "from lib.R use N\nfrom lib.V use Box, same\n\npub kept : Box → Box\nkept b = same b\n\nmod _ (b : Box) where\n  {line}\n\n  \
         pub t : (x : N) → Id N (x ∙ x ∙ x) ((x ∙ x) ∙ x)\n  t x = refl\n"
    )
}

/// The same in a `where` block.
fn in_a_clause(line: &str) -> String {
    format!(
        "from lib.R use N\nfrom lib.V use Box, same\n\npub kept : Box → Box\nkept b = same b\n\npub t : Box → N → N\nt b x = x\n  where\n    {line}\n\n    \
         grouped : Id N (x ∙ x ∙ x) ((x ∙ x) ∙ x)\n    grouped = refl\n"
    )
}

const LINES: [&str; 5] = [
    "open b.ops use ◌∙◌",
    "open b use ops.{◌∙◌}",
    "open b use ops.◌∙◌",
    "open (same b).ops use ◌∙◌",
    "open same b use ops.{◌∙◌}",
];

/// A check over the cache says what a check from nothing says: after the fixity of the record has changed, after the value's type has come to be another record, and
/// after an edit of the file itself, over which the line comes from its record.
#[test]
fn over_the_cache_an_opened_operator_has_the_fixity_that_it_has_from_nothing() {
    let readers = [reader, in_a_clause].map(|reader| LINES.map(|line| (line, reader)));
    for (n, (line, reader)) in readers.into_iter().flatten().enumerate() {
        let tree = Tree::new(
            &format!("open-by-type-{n}"),
            &[
                LIB,
                ("src/R.antt", &records("infixl", "infixr")),
                ("src/V.antt", &values("Left")),
                ("src/U.antt", &reader(line)),
            ],
        );
        let more = format!("{}\npub more : Type 0\nmore = N\n", reader(line));
        for (file, text, admitted) in [
            ("src/U.antt", reader(line), true),
            ("src/U.antt", more.clone(), true),
            ("src/R.antt", records("infixr", "infixr"), false),
            ("src/R.antt", records("infixl", "infixr"), true),
            ("src/V.antt", values("Right"), false),
            ("src/U.antt", reader(line), false),
            ("src/R.antt", records("infixl", "infixl"), true),
            ("src/U.antt", more, true),
            ("src/V.antt", values("Left"), true),
        ] {
            std::fs::write(tree.path(file), &text).expect("written");
            let from_nothing = refused_in(&tree, &["U"], false);
            assert_eq!(
                from_nothing.is_empty(),
                admitted,
                "{line}: {from_nothing:?}"
            );
            for _ in 0..2 {
                assert_eq!(
                    refused_in(&tree, &["U"], true),
                    from_nothing,
                    "{line}: {text}"
                );
            }
        }
    }
}

/// Ahead of the text below the line the match has no recursive call, and a case `z`, where `o` is an `L`. With the call the match has no such case, and `o` is an `R`. The controls: a
/// fixity line; one record in both cases.
#[test]
fn a_line_that_opens_another_record_than_was_found_ahead_is_refused() {
    let text = "record R : Type 0 where\n  infixr 6 ◌∙◌\n  ◌∙◌ : N → N → N\n\nabbrev T : N → Type 0\nT z = L\nT (s n) = R\n\n\
                data Fin : N → Type 0 where\n  fz : {n : N} → Fin (s n)\n  fs : {n : N} → Fin n → Fin (s n)\n\n\
                data D : N → Type 0 where\n  c0 : (m : N) → D m\n  c : (m : N) → D m → D m\n\n\
                f : (n : N) (b : Fin n) → D n → T n → N\nf n b (c0 m) o = z\nf (s n) fz (c m d) o = z\nf n b (c m d) o = f n b d o ∙ z ∙ z\n  where\n    open o use ◌∙◌\n";
    let all = antt_terms::store::Limits::DEFAULT_MAX_STEPS;
    let (status, errors, _) = told(text, false, all);
    assert_eq!(
        (status, &errors[..]),
        (Status::Rejected, &["Scope ◌∙◌".into()][..])
    );
    for (this, that) in [
        ("    open o", "    infixl 6 ◌∙◌\n    open o"),
        ("T z = L", "T z = R"),
    ] {
        assert_eq!(
            told(&text.replace(this, that), false, all).0,
            Status::Admitted
        );
    }
}

/// Ahead of the text below it the line's first search stops at its bound, and the second opens `L`. So it is in the function's own run, though `computed` has been computed there: a call
/// is a task of its own. `grouped` holds of `L`'s operator, and of `R`'s under no fixity line.
#[test]
fn a_line_opens_the_record_that_was_found_ahead() {
    let text = "record R : Type 0 where\n  infixr 6 ◌∙◌\n  ◌∙◌ : N → N → N\n\nrecord Packed : Type 1 where\n  T : Type 0\n  value : T\n\n\
                abbrev unpacked : (p : Packed) → p.T\nunpacked p = p.value\n\nabbrev add : N → N → N\nadd z b = b\nadd (s a) b = s (add a b)\n\n\
                abbrev mul : N → N → N\nmul z b = z\nmul (s a) b = add b (mul a b)\n\nabbrev drop : N → N\ndrop z = z\ndrop (s n) = drop n\n\n\
                abbrev Same : N → N → Type 0\nSame a b = (i : 𝕀) → N [ i = 0 ↦ a | i = 1 ↦ b ]\n\nabbrev dear : N\ndear = drop (mul 60 60)\n\n\
                abbrev by_r : R → Same dear z → Packed\nby_r m p = record { T = R; value = m }\n\nabbrev by_l : L → Packed\nby_l m = record { T = L; value = m }\n\n\
                f : L → R → N\nf m n = unfold sealed in z\n  where\n    computed : Same dear z\n    computed i = z\n\n    \
                open unpacked (first_of (search (by_r n) steps 800, search (by_l m))) use ◌∙◌\n\n    \
                grouped : Same (n.◌∙◌ (n.◌∙◌ z z) z) (n.◌∙◌ (n.◌∙◌ z z) z)\n    grouped i = z ∙ z ∙ z\n";
    let all = antt_terms::store::Limits::DEFAULT_MAX_STEPS;
    let with_a_line = text.replace("    open unpacked", "    infixl 6 ◌∙◌\n    open unpacked");
    for text in [text, &with_a_line] {
        assert_eq!(told(text, false, all).0, Status::Rejected);
        let of_l = text.replace("n.◌∙◌", "m.◌∙◌");
        assert_eq!(told(&of_l, false, all).0, Status::Admitted);
    }
}

/// The reading that finds which modules a text needs types nothing, and knows no fixity of an opened operator. It still reads every name: a leaf that
/// is used behind such an operator counts as used, and one that nothing uses as unused.
#[test]
fn the_unused_leaves_of_a_text_with_an_opened_operator_are_exact() {
    let (records, values) = (records("infixl", "infixr"), values("Left"));
    for reader in [
        "from lib.R use N, z, Right\nfrom lib.V use Box\n\nmod _ (b : Box) where\n  open b use ops.{◌∙◌}\n\n  pub t : N → N\n  t x = x ∙ x ∙ z\n",
        "from lib.R use N, z, Right\nfrom lib.V use Box\n\npub t : Box → N → N\nt b x = x ∙ x ∙ z\n  where\n    open b use ops.{◌∙◌}\n",
    ] {
        let files = [("lib.R", &*records), ("lib.V", &values), ("lib.U", reader)];
        let above = run_as(&files, "lib.App", "from lib.U use t\n");
        let below = (above.modules.iter().find(|m| m.name == "lib.U")).expect("it is reported");
        let itself = run_as(&files[..2], "lib.U", reader);
        assert!(above.accepted() && itself.accepted());
        for unused in [&below.unused, &itself.unused] {
            let unused: Vec<_> = unused.iter().map(|at| at.text(reader)).collect();
            assert_eq!(unused, ["Right"]);
        }
    }
}

const SIDES: &str = "data N : Type 0 where\n  z : N\n  s : N → N\n\ndata Side : Type 0 where\n  l : Side\n  r : Side\n\n\
                     record L : Type 0 where\n  infixl 6 ◌∙◌\n  ◌∙◌ : N → N → N\n  e : N\n\nabbrev Of : Side → Type 0\nOf l = L\nOf r = N\n\n\
                     wrong : Type 0\nwrong = Type 0\n\nsealed : Type 0\nsealed = L\n\n";

/// Of `f` in `text`: its status, each error's kind and place and each note, and whether it stands by its signature.
fn told(text: &str, allow_holes: bool, max_steps: u64) -> (Status, Vec<String>, bool) {
    let text = format!("{SIDES}{text}");
    antt_terms::with_large_stack(move |stack| {
        let limits = antt_terms::store::Limits::on(stack).with_max_steps(max_steps);
        let options = CheckOptions {
            allow_holes,
            ..CheckOptions::under(limits)
        };
        let c = check_with(&text, "lib.U", &mut NoModules, options);
        let mut named = c.decls.iter().filter(|d| d.name == "f");
        let f = named.next().expect("it is reported");
        assert!(named.next().is_none() && c.stopped.is_none(), "{text}");
        let said = |e: &ElabError| format!("{:?} {}", e.kind, e.span.text(&text));
        let notes = f.notes.iter().map(|(_, words)| words.clone());
        let said = f.errors.iter().map(said).chain(notes);
        // (a place may hold the right side, with the operator or without)
        let said = said.map(|said| said.replace(" ∙ e", ""));
        (f.status, said.collect(), f.assumed)
    })
}

/// A line that lists an operator is asked about before the text below it is read, and one that lists none is not. The function gets the same status, errors and notes
/// either way, with holes allowed too: where the question finds nothing, the function's own run reports.
#[test]
fn an_operator_in_the_list_of_a_where_blocks_line_moves_no_verdict() {
    let all = antt_terms::store::Limits::DEFAULT_MAX_STEPS;
    for (head, value, status) in [
        ("f : L → N\nf m", "m", Status::Admitted),
        ("f : (d : Side) → Of d → N\nf d m", "m", Status::Rejected),
        ("f : N → N\nf m", "m", Status::Rejected),
        ("f : L → z\nf m", "m", Status::Rejected),
        ("f : _ → N\nf m", "m", Status::Unsolved),
        ("f : ? → N\nf m", "m", Status::Rejected),
        ("f : L → ?\nf m", "m", Status::HasHoles),
        ("f : Side → L → N\nf l m = z\nf z m", "m", Status::Rejected),
        (
            "f : Side → L → N\nf l m n = z\nf r m n",
            "m",
            Status::Rejected,
        ),
        ("f : Side → L → N\nf r m", "m", Status::Rejected),
        ("f : N → N\nf z = z\nf (s (n → m))", "m", Status::Rejected),
        (
            "f : Side → L → N\nf l m = z\nf r m = z\nf l m",
            "m",
            Status::Rejected,
        ),
        ("f : Id Side l r → L → N\nf refl m", "m", Status::Rejected),
        ("f : N → L → N\nf (s n) m = z\nf l m", "m", Status::Rejected),
        ("f : {! L !} → N\nf m", "m", Status::Rejected),
        (
            "f : (p : Side × N) → Id Side p.0 l → Of p.0 → N\nf p refl m",
            "m",
            Status::Admitted,
        ),
        ("f : L → N\nf m", "m.e", Status::Rejected),
        ("f : L → N\nf m", "m.nope", Status::Rejected),
        ("f : wrong → L → N\nf w m", "m", Status::Skipped),
    ] {
        let text = |list: &str| {
            let body = if list == "e" { "e" } else { "e ∙ e ∙ e" };
            format!("{head} = {body}\n  where\n    open {value} use {list}\n")
        };
        assert_eq!(told(&text("e"), false, all).0, status, "{head}");
        for holes in [false, true] {
            let (without, with) = (
                told(&text("e"), holes, all),
                told(&text("e, ◌∙◌"), holes, all),
            );
            assert_eq!(without, with, "{head}, {value}, {holes}");
        }
    }
}

/// A term is read once, where the line stands: what is wrong with it is told there, and a written signature `_` still says nothing.
#[test]
fn a_term_that_a_where_block_opens_is_refused_at_its_place() {
    let all = antt_terms::store::Limits::DEFAULT_MAX_STEPS;
    let same = "same : L → N → L\nsame m n = m\n\n";
    for (block, said) in [
        ("open same m z use e", None),
        ("open s m.e use e", Some("ExpectedRecord s m.e")),
        ("open same l z use e", Some("ConstructorOfWrongType l")),
        ("open same m _ use e", Some("CannotInfer _")),
        (
            "open record { e = z } use e",
            Some("CannotInfer record { e = z }"),
        ),
        ("open f m use e", Some("Scope f")),
        (
            "k : _\n    k = m\n\n    open k use e",
            Some("CannotInfer _"),
        ),
    ] {
        for list in ["use e", "use e, ◌∙◌"] {
            let block = block.replace("use e", list);
            let text = format!("{same}f : L → N\nf m = e\n  where\n    {block}\n");
