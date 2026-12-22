













                "{apart}: {said:?}"
                "{said:?}"
                "{said:?}"
                &file[..at],
                &file[end..file.len() - bytes],
                .expect("its end");
                .iter()
                .position(|b| *b == b'\n')
                b"--@ reads incomplete",
                matches!(&said, CheckedFile::PassedOver(why) if why.contains("checked by another-build")),
                matches!(&said, CheckedFile::PassedOver(why) if why.contains("does not list the module's reads")),
                matches!(kept, CheckedFile::Held(Validity::Loaded { reads }) if reads > 0)
                matches!(kept, CheckedFile::Held(Validity::Unopened { reads }) if reads > 0)
                matches!(said, CheckedFile::Held(Validity::Unopened { reads }) if reads > 0),
             abbrev pub f : Two → Two\nf x = h x\n\nabbrev pub g : Two → Two\ng x = h (same x)\n"
             abbrev pub pick : {{{a} : Two}} → Box {a} → Two\npick _ = tt\n"
            "--@ kernel another-build"
            "{TWO}abbrev Alias : Type 0\nAlias = Two\n\nabbrev same : Two → Two\nsame x = x\n\npub h : {ty} → Two\nh x = tt\n\n\
            "{TWO}abbrev k : Two → Two\nk _ = tt\n\nabbrev u : Two\nu = {body}\n\nabbrev pub v : Two\nv = u\n"
            "{TWO}pub data Box (x : Two) : Type 0 where\n  box : Box x\n\n\
            &mut MemoryModules(files.into_iter().collect()),
            &own
            &roots,
            (said.split(' ').nth(1).and_then(|n| n.parse().ok())).expect("the list's length");
            ),
            ),
            ),
            + file[at..]
            ..CheckOptions::on(stack)
            .concat(),
            .expect("its end");
            .iter()
            .position(|b| *b == b'\n')
            ]
            cache,
            dir: dir.0.clone(),
            false => assert!(
            false => assert!(matches!(said, CheckedFile::Held(_)), "{apart}: {said:?}"),
            false => file.clone(),
            false => {
            options,
            panic!("{tag}, apart: {apart}: {said:?}")
            session_wanted: !apart,
            std::env::temp_dir().join(format!("antt-file-parts-{tag}-{}", std::process::id()));
            threads: 0,
            true => [
            true => assert!(
            true => assert!(
            true => {
            }
            }
        "con-shared Low.D Low.c",
        "con-shared",
        "from Low use Two, tt, f, g\n\n{PATH}abbrev pub same : Path Two (f tt) (g tt)\nsame = λ _. f tt\n"
        "from Low use Two, tt, v\n\n{PATH}abbrev pub same : Path Two v tt\nsame = λ _. tt\n"
        "interface Low.h",
        "interface",
        &top,
        (&low(""), &low(other)),
        (&low("Two"), &low("Alias")),
        )
        )
        )
        );
        + file[at..]
        .path_of("Top");
        assert!(c.accepted(), "{:?}", c.modules);
        assert!(on_its_reads, "{tag}, apart: {apart}: {kept:?}");
        assert!(why.ends_with(&ends), "{tag}, apart: {apart}: {why}");
        assert_eq!(top_s_file(&dir.0, &low, top, apart), CheckedFile::NotFound);
        assert_eq!(top_s_file(&dir.0, &low, top, true), CheckedFile::NotFound);
        assert_eq!(top_s_file(&dir.0, low.0, top, apart), CheckedFile::NotFound);
        c.module("Top").expect("reported").checked_file.clone()
        Dir(dir)
        dir: dir.to_path_buf(),
        dir: dir.to_path_buf(),
        format!(
        format!(
        format!(
        format!("from Low use Two, r, s\n\n{PATH}abbrev pub same : Path Two r s\nsame = λ _. r\n");
        let _ = std::fs::remove_dir_all(&dir);
        let _ = std::fs::remove_dir_all(&self.0);
        let at = (file.windows(line.len()).position(|w| w == line)).expect("the line");
        let bytes: usize =
        let c = c.expect("the session opens");
        let c = check_modules(
        let CheckedFile::PassedOver(why) = &said else {
        let dir =
        let dir = Dir::new(&format!("build-{apart}-{other}"));
        let dir = Dir::new(&format!("no-list-{cut}"));
        let dir = Dir::new(&format!("{tag}-{apart}"));
        let end = at
        let ends = format!(": {read} reads differently");
        let file = std::fs::read(&path).expect("Top's cached file");
        let forged = match cut {
        let kept = top_s_file(&dir.0, &more, top, apart);
        let line = b"--@ reads complete ";
        let more = format!("{}\nunread : Two\nunread = ff\n", low.0);
        let on_its_reads = match apart {
        let options = CheckOptions {
        let path = Cache {
        let roots = ["Low", "Top"].map(String::from);
        let said = String::from_utf8_lossy(&file[at + line.len()..end]).into_owned();
        let said = top_s_file(&dir.0, &low, top, apart);
        let said = top_s_file(&dir.0, &low, top, true);
        let said = top_s_file(&dir.0, low.1, top, apart);
        let sealed = antt_elab::artifact::resealed(&forged).expect("a body line");
        let with = if other {
        match cut {
        match other {
        std::fs::write(&path, sealed).expect("written");
        threads: 0,
        threads: 0,
        top,
        with_the_line(&dir.0, "--@ kernel ", with);
        }
        }
        }
        } else {
        };
        };
        };
        };
        };
    );
    );
    );
    );
    .path_of("Top");
    antt_terms::with_large_stack(move |stack| {
    fn drop(&mut self) {
    fn new(tag: &str) -> Dir {
    for (apart, other) in [(true, false), (true, true), (false, false), (false, true)] {
    for apart in [true, false] {
    for cut in [false, true] {
    let (before, after) = (format!("{TWO}{p}{q}{rest}"), format!("{TWO}{q}{p}{rest}"));
    let (p, q) = ("abbrev p : Two\np = tt\n\n", "abbrev q : Two\nq = tt\n\n");
    let _ = std::fs::remove_file(cache.judged_path());
    let at = (file.windows(line.len()).position(|w| w == line.as_bytes())).expect("the line");
    let cache = Cache {
    let cache = Some(cache);
    let end = at
    let file = std::fs::read(&path).expect("Top's cached file");
    let files = [("Low", low), ("Top", top)].map(|(n, t)| (n.to_string(), t.to_string()));
    let forged = [&file[..at], with.as_bytes(), &file[end..]].concat();
    let low = format!("{TWO}abbrev pub v : Two\nv = tt\n");
    let low = format!("{TWO}abbrev pub v : Two\nv = tt\n");
    let low = |a: &str| {
    let low = |body: &str| {
    let low = |other: &str| format!("{TWO}pub data D : Type 0 where\n  c : D\n{other}");
    let low = |ty: &str| {
    let other = "\ndata E : Type 0 where\n  c : E\n";
    let own = format!("--@ kernel {}", antt_elab::artifact::kernel_id());
    let path = Cache {
    let read = "the order of the definitions from Low.p to Low.s";
    let rest = "abbrev pub r : Two\nr = p\n\nabbrev pub s : Two\ns = q\n";
    let sealed = antt_elab::artifact::resealed(&forged).expect("a body line");
    let top =
    let top = "from Low use D, c\n\nabbrev pub found : D\nfound = search (c)\n";
    let top = "from Low use Two, tt, Box, box, pick\n\nabbrev b : Box tt\nb = box\n\nabbrev pub w : Two\nw = pick b\n";
    let top = "from Low use Two, v\n\nabbrev pub w : Two\nw = v\n";
    let top = "from Low use Two, v\n\nabbrev pub w : Two\nw = v\n";
    let top = format!(
    let top = format!(
    one_read(
    one_read(
    one_read("body", (&low("tt"), &low("k ff")), &top, "body Low.u");
    one_read("scope", (&low("a"), &low("b")), top, "scope Low.pick");
    one_read("standing", (&before, &after), &top, read);
    std::fs::write(&path, sealed).expect("written");
    }
    }
    }
    }
    }
    }
    })
    };
    };
    };
    };
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `incremental_oracle.rs`, which edits at random, does not tell the reads apart.
//! one part at a time. A case here makes one recorded read stale and nothing else, and says which.
//! The rule by which a module's cached file is kept after an edit below it (docs/packaging.md, "Loading", "Judged apart"),
///
/// `--@ kernel` line. The same file sealed again with its own line is kept.
/// `apart`: the caller wants no session back, so a file may be judged by the other modules' files alone.
/// `Low` and `Top`, which imports it, checked over the cache `dir`. What the run made of `Top`'s cached file.
/// `Top` names `v` alone, and conversion unfolds `u` behind it.
/// `Top` names neither `h` nor `Alias`. Conversion comes to `h` under `f` and `g`, and compares its arguments at its type. (`h` is `pub`, since an `abbrev pub` may name no
/// `Top` read nothing of, `Top`'s file is kept on its reads. With `low.1` for `Low` it is passed over for `read` alone.
/// `Top`'s cached file in `dir`, with the line that begins `line` replaced by `with`, and sealed again.
/// A directory of one case's own, removed when dropped.
/// A file that another build of antt left in the cache is not taken, though the text and every module that it looked
/// A file that does not list all that its module read says so (`--@ reads incomplete`). There is then nothing to judge it
/// A row's hash has the names of the implicit arguments, which no hash of the kernel's sees.
/// Asserts, on both roads. Over the cache that `low.0` and `top` left, with a private definition added to `Low`, which
/// at are as it saw them. A test has one build. So the file is made from this build's, by naming another build on its
/// by, so it is not kept, though nothing has moved. No text of ours leaves such a file:
/// is taken away before each run: then every module is visited.
/// Of two definitions of `Low` conversion unfolds first the one that stands later. `p` and `q`, which change places, are
/// private definition that stays shut.)
/// private or not, has a constructor so named.
/// private, so `Low`'s table as `Top` sees it stays as it was.
/// The note on `Top`'s `search` prints `c` by its name alone while no other data type of `Low`,
/// These tests are of how a cached FILE is judged. A root that stands as judged is not visited, and its file is not looked at. So the record of what was judged
/// this one is made from an honest file, by cutting the list off. The same file sealed again as it was is kept.
const PATH: &str = "abbrev Path : (A : Type 0) → A → A → Type 0\nPath A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n\n";
const TWO: &str = "pub data Two : Type 0 where\n  ff : Two\n  tt : Two\n\n";
fn a_body_read_by_itself_turns_a_file_down() {
fn a_file_that_another_build_wrote_is_not_kept() {
fn a_file_that_does_not_list_its_reads_is_not_kept() {
fn a_read_of_the_order_of_two_definitions_by_itself_turns_a_file_down() {
fn a_read_of_who_shares_a_constructor_s_name_by_itself_turns_a_file_down() {
fn a_scope_read_by_itself_turns_a_file_down() {
fn an_interface_read_by_itself_turns_a_file_down() {
fn one_read(tag: &str, low: (&str, &str), top: &str, read: &str) {
fn top_s_file(dir: &Path, low: &str, top: &str, apart: bool) -> CheckedFile {
fn with_the_line(dir: &Path, line: &str, with: &str) {
impl Dir {
impl Drop for Dir {
struct Dir(PathBuf);
use antt_elab::artifact::Validity;
use antt_elab::session::{Cache, CheckOptions, CheckedFile, MemoryModules, check_modules};
use std::path::{Path, PathBuf};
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
}
}
