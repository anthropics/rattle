// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The rule by which a module's cached file is kept after an edit below it (docs/packaging.md, "Loading", "Judged apart"),
//! one part at a time. A case here makes one recorded read stale and nothing else, and says which.
//! `incremental_oracle.rs`, which edits at random, does not tell the reads apart.

use antt_elab::artifact::Validity;
use antt_elab::session::{Cache, CheckOptions, CheckedFile, MemoryModules, check_modules};
use std::path::{Path, PathBuf};

/// A directory of one case's own, removed when dropped.
struct Dir(PathBuf);
impl Dir {
    fn new(tag: &str) -> Dir {
        let dir =
            std::env::temp_dir().join(format!("antt-file-parts-{tag}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        Dir(dir)
    }
}
impl Drop for Dir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// `Low` and `Top`, which imports it, checked over the cache `dir`. What the run made of `Top`'s cached file.
/// `apart`: the caller wants no session back, so a file may be judged by the other modules' files alone.
///
/// These tests are of how a cached FILE is judged. A root that stands as judged is not visited, and its file is not looked at. So the record of what was judged
/// is taken away before each run: then every module is visited.
fn top_s_file(dir: &Path, low: &str, top: &str, apart: bool) -> CheckedFile {
    let files = [("Low", low), ("Top", top)].map(|(n, t)| (n.to_string(), t.to_string()));
    let cache = Cache {
        dir: dir.to_path_buf(),
        threads: 0,
    };
    let _ = std::fs::remove_file(cache.judged_path());
    let cache = Some(cache);
    antt_terms::with_large_stack(move |stack| {
        let options = CheckOptions {
            cache,
            session_wanted: !apart,
            ..CheckOptions::on(stack)
        };
        let roots = ["Low", "Top"].map(String::from);
        let c = check_modules(
            &roots,
            &mut MemoryModules(files.into_iter().collect()),
            options,
        );
        let c = c.expect("the session opens");
        assert!(c.accepted(), "{:?}", c.modules);
        c.module("Top").expect("reported").checked_file.clone()
    })
}

const TWO: &str = "pub data Two : Type 0 where\n  ff : Two\n  tt : Two\n\n";
const PATH: &str = "abbrev Path : (A : Type 0) → A → A → Type 0\nPath A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n\n";

/// Asserts, on both roads. Over the cache that `low.0` and `top` left, with a private definition added to `Low`, which
/// `Top` read nothing of, `Top`'s file is kept on its reads. With `low.1` for `Low` it is passed over for `read` alone.
fn one_read(tag: &str, low: (&str, &str), top: &str, read: &str) {
    for apart in [true, false] {
        let dir = Dir::new(&format!("{tag}-{apart}"));
        assert_eq!(top_s_file(&dir.0, low.0, top, apart), CheckedFile::NotFound);
        let more = format!("{}\nunread : Two\nunread = ff\n", low.0);
        let kept = top_s_file(&dir.0, &more, top, apart);
        let on_its_reads = match apart {
            true => {
                matches!(kept, CheckedFile::Held(Validity::Unopened { reads }) if reads > 0)
            }
            false => {
                matches!(kept, CheckedFile::Held(Validity::Loaded { reads }) if reads > 0)
            }
        };
        assert!(on_its_reads, "{tag}, apart: {apart}: {kept:?}");
        let said = top_s_file(&dir.0, low.1, top, apart);
        let CheckedFile::PassedOver(why) = &said else {
            panic!("{tag}, apart: {apart}: {said:?}")
        };
        let ends = format!(": {read} reads differently");
        assert!(why.ends_with(&ends), "{tag}, apart: {apart}: {why}");
    }
}

/// A row's hash has the names of the implicit arguments, which no hash of the kernel's sees.
#[test]
fn a_scope_read_by_itself_turns_a_file_down() {
    let low = |a: &str| {
        format!(
            "{TWO}pub data Box (x : Two) : Type 0 where\n  box : Box x\n\n\
             abbrev pub pick : {{{a} : Two}} → Box {a} → Two\npick _ = tt\n"
        )
    };
    let top = "from Low use Two, tt, Box, box, pick\n\nabbrev b : Box tt\nb = box\n\nabbrev pub w : Two\nw = pick b\n";
    one_read("scope", (&low("a"), &low("b")), top, "scope Low.pick");
}

/// `Top` names neither `h` nor `Alias`. Conversion comes to `h` under `f` and `g`, and compares its arguments at its type. (`h` is `pub`, since an `abbrev pub` may name no
/// private definition that stays shut.)
#[test]
fn an_interface_read_by_itself_turns_a_file_down() {
    let low = |ty: &str| {
        format!(
            "{TWO}abbrev Alias : Type 0\nAlias = Two\n\nabbrev same : Two → Two\nsame x = x\n\npub h : {ty} → Two\nh x = tt\n\n\
             abbrev pub f : Two → Two\nf x = h x\n\nabbrev pub g : Two → Two\ng x = h (same x)\n"
        )
    };
    let top = format!(
        "from Low use Two, tt, f, g\n\n{PATH}abbrev pub same : Path Two (f tt) (g tt)\nsame = λ _. f tt\n"
    );
    one_read(
        "interface",
        (&low("Two"), &low("Alias")),
        &top,
        "interface Low.h",
    );
}

/// `Top` names `v` alone, and conversion unfolds `u` behind it.
#[test]
fn a_body_read_by_itself_turns_a_file_down() {
    let low = |body: &str| {
        format!(
            "{TWO}abbrev k : Two → Two\nk _ = tt\n\nabbrev u : Two\nu = {body}\n\nabbrev pub v : Two\nv = u\n"
        )
    };
    let top = format!(
