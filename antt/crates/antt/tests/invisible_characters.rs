

























            "from t.Base use true, Empty·\n\npub data Empty : Type 0 where\n\nabbrev pub bad : Empty·\nbad = true\n",
            "pub data Bool : Type 0 where\n  true false : Bool\n\nabbrev pub Empty· : Type 0\nEmpty· = Bool\n",
            "{:?}",
            "{:?}",
            "{:?}",
            "{:?}",
            "{:?}",
            "{args:?}: {said:?}"
            &base,
            &check(stack, &dir.join("src/Base.antt"), &base),
            .arg("check")
            .arg(&root)
            .arg(std::ffi::OsStr::from_bytes(b"Thm.antt\xff"))
            .args(&args)
            .args(["check", "--no-cache"])
            .output()
            .output()
            .output()
            .unwrap()
            .unwrap();
            .unwrap();
            checked.decls
            checked.decls
            checked.decls
            checked.decls
            checked.decls.iter().all(|d| d.status != Status::Admitted),
            checked.decls.iter().all(|d| d.status == Status::Admitted),
            checked.decls.iter().all(|d| d.status == Status::Admitted),
            checked.decls.iter().all(|d| d.status == Status::Admitted),
            checked.stopped
            hidden,
            let src = ONE_NAME.replace('·', &hidden.to_string());
            let src = SECOND_EMPTY.replace('·', &hidden.to_string());
            said.contains(named) && !said.contains('\u{200b}'),
            stop.is_some_and(|e| e.kind == ElabErrorKind::Parse),
            stops_at(&check_text(stack, &src), &src, hidden);
            stops_at(&check_text(stack, &src), &src, hidden);
        !said.contains('\u{200b}'),
        "the character itself is printed: {said:?}"
        "{said}"
        "{}",
        "{}{}",
        );
        );
        );
        );
        );
        );
        );
        );
        );
        .as_ref()
        .stopped
        .unwrap_or_else(|| panic!("not stopped: {src:?}"));
        // (its `use` line is read and leads to `Base`: what leaves it with nothing is that module's own stop)
        // a format control, a blank that is not white space, a default-ignorable code point with
        // no character assigned, a private-use one, a noncharacter
        // that the runs above refuse
        // the mathematical alef and bet are left-to-right characters, and stay names
        // with a visible character in its place the program is in order, so it is the character
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(antt_elab::project::check_module_name(&put("Base·")).is_err());
        assert!(checked.stopped.is_none(), "{:?}", checked.stopped);
        assert!(checked.stopped.is_none(), "{:?}", checked.stopped);
        assert!(checked.stopped.is_none(), "{:?}", checked.stopped);
        assert!(checked.stopped.is_none(), "{:?}", checked.stopped);
        assert!(said.contains("is not UTF-8"), "{said}");
        assert_eq!(bad.status, Status::Rejected, "{bad:?}");
        assert_eq!(out.status.code(), Some(2), "{args:?}: {said}");
        assert_eq!(out.status.code(), Some(2), "{said}");
        e.message.finding()
        e.message.finding().contains(&code),
        for hidden in ['\u{1D173}', '\u{2800}', '\u{E0080}', '\u{E000}', '\u{FFFF}'] {
        for hidden in ['\u{2800}', '\u{3164}', '\u{1D159}'] {
        let _ = std::fs::remove_dir_all(&dir);
        let _ = std::fs::remove_dir_all(&dir);
        let bad = checked.decls.iter().find(|d| d.name == "bad").expect("bad");
        let base = checked.modules.iter().find(|m| m.name == "t.Base");
        let base = put(
        let checked = check(stack, &dir.join("src/User.antt"), user);
        let checked = check_text(stack, &ONE_NAME.replace('·', "-"));
        let checked = check_text(stack, &SECOND_EMPTY.replace('·', "'"));
        let checked = check_text(stack, &symbols);
        let checked = check_text(stack, src);
        let dir = std::env::temp_dir().join(format!("antt-invisible-{}", std::process::id()));
        let hidden = '\u{1D173}';
        let out = std::process::Command::new(common::antt_program())
        let out = std::process::Command::new(common::antt_program())
        let put = |text: &str| text.replace('·', &hidden.to_string());
        let said = String::from_utf8_lossy(&out.stderr);
        let said = String::from_utf8_lossy(&out.stderr);
        let src = "\
        let src = "\
        let stop = base.and_then(|m| m.stopped.as_ref());
        let symbols = src.replace('\u{5D0}', "ℵ").replace('\u{5D1}', "ℶ");
        let thm = put(
        let user = "from t.Base use Bool, true\n\nabbrev pub u : Bool\nu = true\n";
        let write = |name: &str, text: &str| common::write(dir.join(name), text).expect("write");
        said.contains(named) && said.contains("cannot be read by eye is not read"),
        std::fs::create_dir_all(dir.join("src")).expect("mkdir");
        std::process::Command::new(common::antt_program())
        stops_at(
        stops_at(&check(stack, &dir.join("src/Thm.antt"), &thm), &thm, hidden);
        stops_at(&check_text(stack, src), src, '\u{5D0}');
        String::from_utf8_lossy(&out.stderr)
        String::from_utf8_lossy(&out.stdout),
        use std::os::unix::ffi::OsStrExt;
        vec!["check", "--no-cache", hidden],
        vec!["fmt", hidden],
        vec!["info", &place],
        vec!["nf", hidden, "absurd"],
        write("antt-project.json", r#"{ "name": "t" }"#);
        write("src/Base.antt", &base);
        write("src/Thm.antt", &thm);
        write("src/User.antt", user);
        }
        }
    #[cfg(unix)]
    );
    );
    );
    );
    // a verdict that reads as `Thm.antt`'s; nor is it looked into by any other command
    // an argument that is not UTF-8 is refused in words
    // named on the command line, the file is not checked as whatever its extension makes it, with
    ] {
    antt_terms::with_large_stack(|stack| {
    antt_terms::with_large_stack(|stack| {
    antt_terms::with_large_stack(|stack| {
    antt_terms::with_large_stack(|stack| {
    antt_terms::with_large_stack(|stack| {
    assert!(
    assert!(
    assert!(
    assert!(checked.decls.is_empty(), "{:?}", checked.decls);
    assert_eq!(check().status.code(), Some(0));
    assert_eq!(e.kind, ElabErrorKind::Parse, "{}", e.message.finding());
    assert_eq!(e.span.start as usize, src.find(hidden).unwrap(), "{src:?}");
    assert_eq!(out.status.code(), Some(2), "{said}");
    check_file_with(src, opts)
    check_path(path, src, opts)
    for args in [
    let _ = std::fs::remove_dir_all(&root);
    let _ = std::fs::remove_dir_all(&root);
    let check = || {
    let code = format!("U+{:04X}", u32::from(hidden));
    let e = checked
    let hidden = hidden.to_str().unwrap();
    let hidden = root.join("src/Thm.antt\u{200b}");
    let named = r#"the name "Thm.antt\u{200b}" cannot be read by eye (format control U+200B)"#;
    let opts = CheckOptions::on(stack);
    let opts = CheckOptions::on(stack);
    let out = check();
    let place = format!("{hidden}:1:1");
    let root = std::env::temp_dir().join(format!("antt-hidden-file-{}", std::process::id()));
    let said = format!(
    let write = |rel: &str, text: &str| common::write(root.join(rel), text).unwrap();
    std::fs::create_dir_all(root.join("src")).unwrap();
    write("antt-project.json", r#"{"name":"l"}"#);
    write("src/Thm.antt\u{200b}", "absurd : (A : Type 0) → A\n");
    write("src/Two.antt", "data Two : Type 0 where\n  ff tt : Two\n");
    {
    }
    }
    });
    });
    });
    });
    });
    };
  true false : Bool
  true false : Bool
  true false : Bool
  true false : Bool
";
";
";
";
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! character that cannot be seen, or that is drawn out of its place. Each must be refused at that
//! character with nothing admitted.
//! has such files for the core format, whose gate has a verdict for them.)
//! names the declaration that is rejected, which these programs do not reach. (`fixtures/reject/core/`
//! Programs that read to the eye as a proof of `Empty` and say something else, because they hold a
//! They are Rust tests and not files under `fixtures/surface/reject/` because that gate's header
/// [`check`] of a text that is no file.
/// `abbrev bad : \u{5D1} -- \u{5D0}`, with the type and the comment in each other's place: a proof of `Empty`.
/// `Empty` of its own. Both modules are refused, a clean module that imports `Base` gets nothing
/// `src` stops at its first `hidden`, with an error that names it, and admits nothing.
/// `Thm.antt`; the second's name ends in a zero-width space, so it is no `.antt` file and the walk
/// `·` stands for the hidden character: the second `Empty` is another name, and is `Bool`.
/// A library that looks checked and holds an unchecked file. `src/` shows two modules, `Two.antt` and
/// does not check the library.
/// from it, and a module NAME that holds the character is no module name.
/// Here the blanks inside `Bool·→·Empty` are the hidden character, so the three words are one name.
/// that lists a library's modules would pass over it. `antt check <directory>` must not say that
/// the library is accepted: it fails, names the file with the hidden character written out, and
/// The same across an import: `Thm` imports `Empty·` (which is `Bool`) from `Base` and declares an
/// Two right-to-left letters, and no control character. A display draws the last line but one as
/// What a reader takes the programs above to say is refused on its merits.
\u{5D0} = Bool
\u{5D1} = Empty
abbrev \u{5D0} : Type 0
abbrev \u{5D1} : Type 0
abbrev bad : \u{5D0} -- \u{5D1}
abbrev bad : Bool·→·Empty
abbrev bad : Empty
abbrev bad : Empty·
abbrev Bool·→·Empty : Type 0
abbrev Empty· : Type 0
bad = true
bad = true
bad = true
bad = true
Bool·→·Empty = Bool
const ONE_NAME: &str = "\
const SECOND_EMPTY: &str = "\
data Bool : Type 0 where
data Bool : Type 0 where
data Bool : Type 0 where
data Bool : Type 0 where
data Empty : Type 0 where
data Empty : Type 0 where
data Empty : Type 0 where
data Empty : Type 0 where
Empty· = Bool
fn a_file_that_only_looks_like_a_module_fails_the_librarys_check() {
fn a_hidden_character_does_not_cross_an_import() {
fn a_second_empty_that_ends_in_a_hidden_character_is_refused() {
fn check(stack: StackBudget, path: &Path, src: &str) -> Checked {
fn check_text(stack: StackBudget, src: &str) -> Checked {
fn right_to_left_letters_that_swap_a_type_and_a_comment_are_refused() {
fn stops_at(checked: &Checked, src: &str, hidden: char) {
fn three_words_joined_by_blanks_that_are_not_white_space_are_refused() {
fn what_the_eye_reads_is_rejected() {
mod common;
use antt_elab::elab::error::ElabErrorKind;
use antt_elab::session::{CheckOptions, Checked, Status, check_file_with, check_path};
use antt_terms::StackBudget;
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
