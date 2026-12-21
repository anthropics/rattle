// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! PRECISION of the per-declaration reuse rule (crate::incr::reuse): which
//! declaration groups a second check elaborates again — the cached-versus-fresh oracle
//! (incremental_oracle.rs) proves reuse SOUND but cannot see a group that re-elaborates
//! needlessly. Each case checks a file into a private cache, changes the text (or not), checks
//! again, and pins exactly which declarations the second check reports as NOT reused; the
//! cross-module cases copy the `incr` fixture library to a scratch directory, edit an IMPORTED
//! module there and check an importer twice. fixtures/surface/libraries/incr's README is the
//! table these cases pin. One case is of soundness, on an edit that the oracle's random ones do not
//! make: a name that moves between a `mod _` block and a clause's generated text.

mod common;

use antt_elab::session::{CheckOptions, Checked, check_path};
use std::path::{Path, PathBuf};

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .canonicalize()
        .expect("antt root")
}

/// A cache directory of this test's own, removed when dropped.
struct Cache(PathBuf);
impl Cache {
    fn new(tag: &str) -> Cache {
        let dir =
            std::env::temp_dir().join(format!("antt-incr-precision-{tag}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        Cache(dir)
    }
    fn opts(&self) -> CheckOptions {
        CheckOptions {
            record_info: false,
            implicits_shown: false,
            no_advice: false,
            for_a_report: false,
            folds: None,
            heads: None,
            parts_of_the_goal: Vec::new(),
            whole_types: None,
            types_within: None,
            computed_types: false,
            normal_form_of: None,
            limits: antt_terms::store::Limits::on(antt_terms::StackBudget::UNLIMITED),
            allow_holes: false,
            natives: antt_terms::native::NativeSet::default(),
            cache: Some(antt_elab::session::Cache {
                dir: self.0.clone(),
                threads: 0,
            }),
            cache_below: Vec::new(),
            passes: Vec::new(),
            carry: None,
            item_encoder: Default::default(),
            axioms: Default::default(),
            session_wanted: true,
            by_statement: true,
            keeps_records: |_, _| true,
            keeps_files: |_| true,
            shows_goals: |_, _| true,
            lists_tactics: |_| false,
            interfaces: Default::default(),
            progress: None,
            places: None,
            kernel: None,
        }
    }
}
impl Drop for Cache {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// The declarations of a check that were ELABORATED (not installed from a record), by name.
fn elaborated(c: &Checked) -> Vec<String> {
    c.decls
        .iter()
        .filter(|d| !d.reused)
        .map(|d| d.name.clone())
        .collect()
}

/// Check `file` with `text`, then with `text2`; what the second check elaborated.
fn second_check(tag: &str, file: &Path, text: &str, text2: &str) -> Vec<String> {
    let cache = Cache::new(tag);
    let a = check_path(file, text, cache.opts());
    assert!(
        a.stopped.is_none(),
        "{tag}: first check stopped: {:?}",
        a.stopped
    );
    assert!(
        a.decls.iter().all(|d| !d.reused),
        "{tag}: a cold check reused something"
    );
    let b = check_path(file, text2, cache.opts());
    assert!(
        b.stopped.is_none(),
        "{tag}: second check stopped: {:?}",
        b.stopped
    );
    elaborated(&b)
}

/// Every module of the `incr` fixture library and every sixth of antt's own lib/, checked twice unchanged:
/// the second check elaborates NOTHING — every kind of group (data, record, mutual,
/// where-bound, open, operator sections, module blocks) installs.
#[test]
fn an_unchanged_file_elaborates_nothing_the_second_time() {
    for (dir, every) in [("fixtures/surface/libraries/incr/src", 1), ("lib/src", 6)] {
        let mut files: Vec<PathBuf> = Vec::new();
        let mut stack = vec![root().join(dir)];
        while let Some(d) = stack.pop() {
            for e in std::fs::read_dir(&d).expect("dir") {
                let p = e.expect("entry").path();
                if p.is_dir() {
                    stack.push(p);
                } else if p.extension().is_some_and(|x| x == "antt") {
                    files.push(p);
                }
            }
        }
        files.sort();
        assert!(!files.is_empty(), "{dir} has modules");
        for f in files.into_iter().step_by(every) {
            let text = std::fs::read_to_string(&f).expect("module text");
            let tag = f.file_stem().unwrap().to_string_lossy().replace('.', "_");
            let again = second_check(&tag, &f, &text, &text);
            assert!(
                again.is_empty(),
                "{}: elaborated again on an unchanged text: {again:?}",
                f.display()
            );
        }
    }
}

/// Inside a `mod _` block, editing one member's BODY re-elaborates that member and the groups
/// that read its body — not its later siblings that only apply it (Blocks.antt: `alsoInBlock`
/// mentions `inBlock` but does not unfold it; `below` applies `alsoInBlock`).
#[test]
fn a_body_edit_inside_a_module_block_spares_the_siblings() {
    let f = root().join("fixtures/surface/libraries/incr/src/Blocks.antt");
    let text = std::fs::read_to_string(&f).expect("Blocks.antt");
    let text2 = text.replace("  inBlock = k + one", "  inBlock = one + k");
    assert_ne!(text, text2);
    assert_eq!(second_check("blocks", &f, &text, &text2), vec!["inBlock"]);
}

/// One import more spares every group that names nothing of it.
#[test]
fn an_import_more_spares_what_does_not_name_it() {
    let f = root().join("fixtures/surface/libraries/incr/src/Blocks.antt");
    let text = std::fs::read_to_string(&f).expect("Blocks.antt");
    let text = format!("use incr.Defs as one_more\n{text}");
    let text2 = format!("use incr.Does as more\n{text}\nabbrev new : Type 1\nnew = Type 0\n");
    assert_eq!(second_check("import", &f, &text, &text2), vec!["new"]);
}

/// What each report says of its group's record, for a file checked over a cache directory
/// (`DeclReport::record`; more cases are in antt-elab's src/tests/entry.rs).
#[test]
fn a_report_says_that_its_record_came_from_the_cache_directory() {
    use antt_elab::session::{RecordFrom, RecordUse};
    let f = root().join("fixtures/surface/libraries/incr/src/Blocks.antt");
    let text = std::fs::read_to_string(&f).expect("Blocks.antt");
    let text2 = text.replace("  inBlock = k + one", "  inBlock = one + k");
    let cache = Cache::new("record-use");
    let said = |c: &Checked| -> Vec<(String, RecordUse)> {
        assert!(c.stopped.is_none() && !c.decls.is_empty());
        (c.decls.iter())
            .map(|d| (d.name.clone(), d.record.clone()))
            .collect()
    };
    for (name, record) in said(&check_path(&f, &text, cache.opts())) {
        assert_eq!(record, RecordUse::NotFound { given: 0 }, "cold: {name}");
    }
    let from = RecordFrom::CacheDirectory;
    for (name, record) in said(&check_path(&f, &text2, cache.opts())) {
        match name.as_str() {
            // (the file has four groups)
            "inBlock" => assert_eq!(record, RecordUse::NotFound { given: 4 }),
            _ => assert_eq!(record, RecordUse::Installed { from }, "warm: {name}"),
        }
    }
    let no_cache = CheckOptions {
        cache: None,
        ..cache.opts()
    };
    for (name, record) in said(&check_path(&f, &text, no_cache)) {
        assert_eq!(record, RecordUse::NotAsked, "no cache: {name}");
    }
}

/// A comment added BETWEEN groups — here between two operators whose fixity lines stand
/// at the top of the file (lib/src/Path.antt's `◌∙◌` and `◌∙⁻¹◌`) — re-elaborates nothing:
/// a fixity line is hashed into each operator's key but is not part of its text.
#[test]
fn a_comment_between_groups_under_a_distant_fixity_line_spares_everything() {
    let f = root().join("lib/src/Path.antt");
    let text = std::fs::read_to_string(&f).expect("Path.antt");
    let anchor = "\nunfoldable pub ◌∙⁻¹◌ {ℓ} :";
    assert!(text.contains(anchor));
    let text2 = text.replace(
        anchor,
        "\n-- (a comment the precision test inserts)\nunfoldable pub ◌∙⁻¹◌ {ℓ} :",
    );
    assert_eq!(
        second_check("path", &f, &text, &text2),
        Vec::<String>::new()
    );
}

/// A comment INSIDE a declaration re-elaborates that declaration alone (its text is in its key).
#[test]
fn a_comment_inside_a_declaration_re_elaborates_only_it() {
    let f = root().join("lib/src/Path.antt");
    let text = std::fs::read_to_string(&f).expect("Path.antt");
    let anchor = "sym' {a = a} p = coe 0 1 (i. p i ≡ a) refl";
    assert!(text.contains(anchor));
    let text2 = text.replace(
        anchor,
        "sym' {a = a} p = -- inside\n  coe 0 1 (i. p i ≡ a) refl",
    );
    assert_eq!(second_check("inside", &f, &text, &text2), vec!["sym'"]);
}

/// A scratch copy of the `incr` fixture library, removed when dropped: for the cases that edit
/// an IMPORTED module between two checks of an importer.
struct Library(PathBuf);
impl Library {
    fn copy(tag: &str) -> Library {
        let dir = std::env::temp_dir().join(format!(
            "antt-incr-precision-lib-{tag}-{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&dir);
        fn cp(from: &Path, to: &Path) {
            std::fs::create_dir_all(to).expect("mkdir");
            for e in std::fs::read_dir(from).expect("dir") {
                let e = e.expect("entry");
                let (s, d) = (e.path(), to.join(e.file_name()));
                if s.is_dir() {
                    cp(&s, &d);
                } else {
                    std::fs::copy(&s, &d).expect("copy");
                }
            }
        }
        cp(&root().join("fixtures/surface/libraries/incr"), &dir);
        Library(dir)
    }
    fn module(&self, name: &str) -> PathBuf {
        self.0.join("src").join(format!("{name}.antt"))
    }
    fn text(&self, name: &str) -> String {
        std::fs::read_to_string(self.module(name)).expect("module text")
    }
}
impl Drop for Library {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// Check module `importer` of a scratch copy of the library, then rewrite module `edited`'s file
/// with `edit` and check `importer` again (its own text unchanged): what the second check of
/// `importer` elaborated.
fn after_editing_an_import(
    tag: &str,
    importer: &str,
    edited: &str,
    edit: impl Fn(&str) -> String,
) -> Vec<String> {
    elaborated(&checked_after_editing_an_import(
        tag, importer, edited, edit,
    ))
}

/// [`after_editing_an_import`]'s second check itself.
fn checked_after_editing_an_import(
    tag: &str,
    importer: &str,
    edited: &str,
    edit: impl Fn(&str) -> String,
) -> Checked {
    let lib = Library::copy(tag);
    let cache = Cache::new(tag);
    let file = lib.module(importer);
    let text = lib.text(importer);
    let a = check_path(&file, &text, cache.opts());
    assert!(
        a.stopped.is_none(),
        "{tag}: first check stopped: {:?}",
        a.stopped
    );
    let before = lib.text(edited);
    let after = edit(&before);
    assert_ne!(before, after, "{tag}: the edit changed nothing");
    common::write(lib.module(edited), after).expect("write the edited import");
    let b = check_path(&file, &text, cache.opts());
    assert!(
        b.stopped.is_none(),
        "{tag}: second check stopped: {:?}",
        b.stopped
    );
    // the second check SAW the edit: the edited import was elaborated from its new source, not
    // loaded from the artifact the first check wrote
    let origin = &b
        .modules
        .iter()
        .find(|m| m.name == format!("incr.{edited}"))
        .unwrap_or_else(|| panic!("{tag}: {edited} is not among {importer}'s modules"))
        .origin;
    assert!(
        origin.taken_from_its_file().is_none(),
        "{tag}: the second check loaded {edited} from its artifact instead of its edited source"
    );
    b
}

/// A plain definition INSERTED above a `mod _` block re-elaborates nothing but itself: not
/// the block's members, not what applies them (Blocks.antt; README "a plain definition
/// inserted").
#[test]
fn a_definition_inserted_above_a_block_re_elaborates_only_itself() {
    let f = root().join("fixtures/surface/libraries/incr/src/Blocks.antt");
    let text = std::fs::read_to_string(&f).expect("Blocks.antt");
    let anchor = "\nmod _ (k : ℕ) where\n";
    assert!(text.contains(anchor));
    let text2 = text.replace(
        anchor,
        "\nabbrev extra : ℕ\nextra = suc one\n\nmod _ (k : ℕ) where\n",
    );
    assert_eq!(
        second_check("insert-blocks", &f, &text, &text2),
        vec!["extra"]
    );
}

/// The same above Recs.antt's block, whose members use `open`ed names: the `open`, `taxi`
/// and `originTaxi` are reused although `taxi`'s scoped form carries the `open` line's
/// token (the key's text extent does not reach back to it).
#[test]
fn a_definition_inserted_above_an_open_re_elaborates_only_itself() {
    let f = root().join("fixtures/surface/libraries/incr/src/Recs.antt");
    let text = std::fs::read_to_string(&f).expect("Recs.antt");
    let anchor = "\nmod _ (pt : Point) where\n";
    assert!(text.contains(anchor));
    let text2 = text.replace(
        anchor,
        "\nabbrev extra : ℕ\nextra = one + two\n\nmod _ (pt : Point) where\n",
    );
    assert_eq!(
        second_check("insert-recs", &f, &text, &text2),
        vec!["extra"]
    );
}

/// A `do` block stands for applications of `◌>>=◌` and `◌>>◌`, which no token of it spells
/// (Does.antt). An edit to the body of either re-elaborates the declaration that holds the block,
/// and the warm check refuses it as a fresh one does.
#[test]
fn a_do_block_depends_on_the_two_names_that_it_stands_for() {
    let f = root().join("fixtures/surface/libraries/incr/src/Does.antt");
    let text = std::fs::read_to_string(&f).expect("Does.antt");
    for (name, old, new) in [
        ("◌>>=◌", "◌>>=◌ m f = f m", "◌>>=◌ m f = f (suc m)"),
        ("◌>>◌", "◌>>◌ m n = n", "◌>>◌ m n = suc n"),
    ] {
        assert!(text.contains(old));
        let text2 = text.replace(old, new);
        let (warm_cache, fresh_cache) = (
            Cache::new(&format!("do-warm-{}", name.len())),
            Cache::new(&format!("do-fresh-{}", name.len())),
        );
        assert!(
            check_path(&f, &text, warm_cache.opts()).accepted(),
            "{name}"
        );
        let warm = check_path(&f, &text2, warm_cache.opts());
        let fresh = check_path(&f, &text2, fresh_cache.opts());
        let verdicts = |c: &Checked| -> Vec<(String, String)> {
            (c.decls.iter())
                .map(|d| (d.name.clone(), format!("{:?}", d.status)))
                .collect()
        };
        assert_eq!(verdicts(&warm), verdicts(&fresh), "{name}");
        assert!(
            !fresh.accepted(),
            "{name}: the edit was to make `ran` false"
        );
        assert_eq!(elaborated(&warm), vec![name, "ran"], "{name}");
    }
}

/// An item added to the list of a `from M use …` line that no declaration uses re-elaborates
/// nothing (Named.antt brings in `one` for nothing).
#[test]
fn an_item_added_to_a_use_line_re_elaborates_nothing() {
    let f = root().join("fixtures/surface/libraries/incr/src/Named.antt");
    let text = std::fs::read_to_string(&f).expect("Named.antt");
    let anchor = "from incr.Base use ℕ, two";
    assert!(text.contains(anchor));
    let text2 = text.replace(anchor, "from incr.Base use ℕ, one, two");
    assert_eq!(
        second_check("using-added", &f, &text, &text2),
        Vec::<String>::new()
    );
}

/// A refusal's SENTENCE states an item as the header lets it be written. The text writes
/// `Base.suc`. When a leaf comes that brings `suc`, a warm run says `suc`, as a fresh one would, and a declaration that states nothing of it is kept.
#[test]
fn a_leaf_that_comes_moves_the_name_that_a_sentence_states() {
    let f = root().join("fixtures/surface/libraries/incr/src/Prints.antt");
    let text = |leaves: &str| {
        format!(
            "from incr.Base use {leaves}\nuse incr.Base\n\nabbrev bad : ℕ\nbad = Base.suc\n\nabbrev fine : ℕ\nfine = Base.one\n"
        )
    };
    let said = |c: &Checked| {
        let bad = (c.decls.iter().find(|d| d.name == "bad")).expect("bad's report");
        bad.errors[0].message.finding().to_string()
    };
    let (before, after) = (text("ℕ"), text("ℕ, suc"));
    let cache = Cache::new("stated-in-a-sentence");
    let cold = check_path(&f, &before, cache.opts());
    assert!(
        said(&cold).starts_with("`Base.suc` is given 0 argument(s)"),
        "{}",
        said(&cold)
    );
    // (A refused declaration is elaborated anew in every run, also where nothing has changed. So a refusal's sentence is never a saved text, and
    // this test does not show that the sentence's read of the header is needed: a note of an admitted declaration would.)
    let unchanged = check_path(&f, &before, cache.opts());
    let bad = (unchanged.decls.iter().find(|d| d.name == "bad")).expect("bad's report");
    assert!(
        !bad.reused && said(&unchanged) == said(&cold),
        "{}",
        said(&unchanged)
    );
    let warm = check_path(&f, &after, cache.opts());
    assert!(
        said(&warm).starts_with("`suc` is given 0 argument(s)"),
        "{}",
        said(&warm)
    );
    let fine = (warm.decls.iter().find(|d| d.name == "fine")).expect("fine's report");
    assert!(fine.reused, "nothing of `fine` rests on that leaf");
