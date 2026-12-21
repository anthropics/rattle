// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `antt fmt` breaks a long line at its loosest operator, and reads the fixities off the modules that the file's `use` lines name.

mod common;

use antt_elab::session::operators::Operator;
use antt_terms::native::{NativeExtension, NativeModule, NativeRegistry, NativeSet};
use std::path::{Path, PathBuf};
use std::process::Command;

const OPS: &str = "infixl 6 ◌+◌\npub ◌+◌ : A\n\ninfixl 7 ◌*◌\npub ◌*◌ : A\n\npub data L : Type 0 where\n  infixr 5 ◌∷◌\n  ◌∷◌ : A\n\npub record R : Type 0 where\n  infixr 1 ◌∗◌\n  pub ◌∗◌ : A\n";

fn project(name: &str, files: &[(&str, &str)]) -> PathBuf {
    let dir = option_env!("CARGO_TARGET_TMPDIR")
        .map_or_else(std::env::temp_dir, PathBuf::from)
        .join(format!("antt-fmt-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    for (file, text) in files {
        let file = dir.join(file);
        std::fs::create_dir_all(file.parent().expect("a folder")).expect("a folder");
        std::fs::write(file, text).expect("a file");
    }
    dir
}

/// The signs that lead lines in the layout of a long term `a first b second c` under `header`, written to `file`; or what antt says.
fn leading(
    dir: &Path,
    file: &str,
    header: &str,
    first: &str,
    second: &str,
) -> Result<String, String> {
    let [a, b, c] = ["a", "b", "c"].map(|name| name.repeat(40));
    let text = format!("{header}\nx = {a} {first} {b} {second} {c}\n");
    std::fs::write(dir.join(file), &text).expect("a file");
    let out = Command::new(common::antt_program())
        .args(["fmt", "--stdout"])
        .arg(dir.join(file))
        .output()
        .expect("antt runs");
    let said = |bytes: &[u8]| String::from_utf8_lossy(bytes).into_owned();
    if !out.status.success() {
        assert_eq!(out.status.code(), Some(1));
        return Err(said(&out.stderr));
    }
    let laid_out = said(&out.stdout);
    let heads = (laid_out.lines()).filter_map(|line| line.split_whitespace().next());
    Ok(heads
        .filter(|head| [first, second].contains(head))
        .collect())
}

#[test]
fn fixities_are_read_off_the_modules_that_the_header_names() {
    let dir = project(
        "operators",
        &[
            ("antt-project.json", r#"{"name": "l"}"#),
            (
                "src/Lib.antt",
                "pub mod Ops\npub mod Pass\npub mod Round\npub mod Other\npub mod Set\npub mod Named\npub mod Shares\nmod Use\n",
            ),
            ("src/Other.antt", "infixl 9 ◌+◌\npub ◌+◌ : A\n"),
            (
                "src/Set.antt",
                "mod Broken\nmod Ops\npub from Broken use *\npub from Ops use *\n",
            ),
            ("src/Set/Broken.antt", "x = (\n"),
            ("src/Set/Ops.antt", OPS),
            ("src/Ops.antt", OPS),
            ("src/Pass.antt", "pub from l.Ops use ◌+◌ as ◌⊕◌, ◌*◌\n"),
            ("src/Round.antt", "pub from l.Round use *\n\npub ◌⊙◌ : A\n"),
            (
                "src/Named.antt",
                "pub from l.Ops A use sep as ◌⋆◌\n\ninfixr 0 ◌⋆◌\n",
            ),
            (
                "src/Shares.antt",
                "from l.Ops use ◌∷◌\n\npub data V : Type 0 where\n  ◌∷◌ : A\n",
            ),
            ("beside/keep", ""),
        ],
    );
    let both = "from l.Ops use ◌+◌, ◌*◌";
    for (file, header, first, second, lead) in [
        ("src/Use.antt", both, "+", "*", "+"),
        ("src/Use.antt", both, "*", "+", "+"),
        ("src/Use.antt", "from l.Pass use ◌⊕◌, ◌*◌", "*", "⊕", "⊕"),
        (
            "src/Use.antt",
            "from l.Pass use ◌⊕◌ as ◌&◌, ◌*◌",
            "*",
            "&",
            "&",
        ),
        ("src/Use.antt", "from l.Ops use ◌+◌, L.◌∷◌", "+", "∷", "∷"),
        ("src/Use.antt", "from l.Ops use ◌+◌, R.◌∗◌", "+", "∗", "∗"),
        (
            "src/Lib.antt",
            "from l.Ops use *\npub mod Ops",
            "*",
            "+",
            "+",
        ),
        // (a leaf covers what a glob brings; a module that cannot be read does not hide what the one beside it declares)
        (
            "src/Lib.antt",
            "from Other use *\nfrom Ops use ◌+◌, ◌*◌\nmod Other\nmod Ops",
            "*",
            "+",
            "+",
        ),
        ("src/Use.antt", "from l.Set use ◌+◌, ◌*◌", "*", "+", "+"),
        // (a constructor that shares its name with one that its module's header brings has that one's fixity)
        (
            "src/Use.antt",
            "from l.Shares use V.◌∷◌\nfrom l.Ops use ◌+◌",
            "+",
            "∷",
            "∷",
        ),
        (
            "src/Lib.antt",
            "from Shares use *\nfrom Ops use ◌+◌\nmod Shares\nmod Ops",
            "+",
            "∷",
            "∷",
        ),
        // (a module states the fixity of what it passes on as an operator)
        (
            "src/Use.antt",
            "from l.Named use ◌⋆◌\nfrom l.Ops use ◌+◌",
            "+",
            "⋆",
            "⋆",
        ),
        (
            "src/Lib.antt",
            "from Named use *\nfrom Ops use ◌+◌\nmod Named\nmod Ops",
            "+",
            "⋆",
            "⋆",
        ),
        (
            "src/Use.antt",
            "from Prim.Native.Nat use ◌+◌, ◌*◌",
            "*",
            "+",
            "+",
        ),
        (
            "src/Use.antt",
            "use Prim.Native.Nat as N\nfrom N use ◌+◌, ◌*◌",
            "*",
            "+",
            "+",
        ),
        // (one with no fixity is broken last; what no line brings is an argument)
        (
            "src/Use.antt",
            "from l.Ops use ◌*◌\nfrom l.Round use ◌⊙◌",
            "⊙",
            "*",
            "*",
        ),
        (
            "src/Use.antt",
            "from l.Ops use ◌*◌\nfrom l.Round use *",
            "+",
            "*",
            "*",
        ),
        // (no `mod` line leads to the file; it lies outside the sources)
        ("src/New.antt", both, "*", "+", "+"),
        ("beside/Part.antt", both, "*", "+", "+"),
    ] {
        let lib = std::fs::read(dir.join("src/Lib.antt")).expect("the root");
        let found = leading(&dir, file, header, first, second);
        assert_eq!(found.as_deref(), Ok(lead), "{file}: {header}");
        std::fs::write(dir.join("src/Lib.antt"), lib).expect("the root");
    }
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn a_line_may_begin_at_a_name_that_another_line_brings() {
    let dir = project(
        "through",
        &[
            ("antt-project.json", r#"{"name": "l"}"#),
            (
                "src/Lib.antt",
                "pub mod Ops\npub mod R\npub mod Row\npub mod Pass\npub mod Both\npub mod Top\npub mod Anew\nmod Use\n",
            ),
            ("src/Ops.antt", OPS),
            (
                "src/R.antt",
                "infixl 9 ◌∗◌\npub ◌∗◌ : A\n\ninfixl 2 ◌⊙◌\npub ◌⊙◌ : A\n",
            ),
            ("src/Row.antt", "pub use l.Ops as O\n"),
            ("src/Pass.antt", "from l.Ops use R\npub from R use ◌∗◌\n"),
            ("src/Both.antt", "pub use l.R\npub from l.Ops use R\n"),
            ("src/Anew.antt", "pub from l.Ops use L, L.◌∷◌ as ◌*◌\n"),
            (
                "src/Top.antt",
                "infixl 9 ◌⊙◌\npub ◌⊙◌ : A\n\npub record R : Type 0 where\n  pub x : A\n",
            ),
        ],
    );
    for (header, sign) in [
        ("from l.Ops use ◌+◌, R\nfrom R use ◌∗◌", "∗"),
        ("from l.Ops use ◌+◌, R as Q\nfrom Q use ◌∗◌ as ◌&◌", "&"),
        ("from l.Ops use ◌+◌, L\nfrom L use ◌∷◌", "∷"),
        ("from l.Ops use ◌+◌\nfrom l.Anew use L\nfrom L use ◌*◌", "*"),
        ("from l.Ops use ◌+◌\nfrom l.Pass use ◌∗◌", "∗"),
        ("use l.Row.O\nfrom O use ◌+◌, R.◌∗◌", "∗"),
        // (a record and a module under one name: the record's field comes first, and what the record lacks is the module's)
        ("use l.R\nfrom l.Ops use ◌+◌, R\nfrom R use ◌∗◌", "∗"),
        ("from l.Ops use ◌+◌\nfrom l.Both use R\nfrom R use ◌∗◌", "∗"),
        ("from l.Ops use ◌+◌\nfrom l.Both use R\nfrom R use ◌⊙◌", "⊙"),
        (
            "use l.R\nfrom l.Ops use ◌+◌\nfrom l.Top use R\nfrom R use ◌⊙◌",
            "⊙",
        ),
    ] {
        let found = leading(&dir, "src/Use.antt", header, "+", sign);
        assert_eq!(found.as_deref(), Ok(sign), "{header}");
    }
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn a_file_is_refused_where_an_operators_module_cannot_be_read() {
    let dir = project(
        "unread",
        &[
            ("p/antt-project.json", r#"{"name": "l"}"#),
            (
                "p/src/Lib.antt",
                "pub mod Gone\npub mod Broken\npub mod Far\npub mod Odd\npub mod Above\n",
            ),
            ("p/src/Odd.antt", "from a/b use syntax ⟦◌⟧, ◌+◌\n"),
            ("p/src/Above/Broken.antt", "x = (\n"),
            ("p/src/Above/Passes.antt", "pub from l.Broken use ◌+◌\n"),
            ("p/src/Broken.antt", "x = (\n"),
            (
                "p/src/Far.antt",
                "pub from l.Nowhere use ◌+◌\npub from l.Far use ◌⊙◌\n",
            ),
            ("alone/keep", ""),
        ],
    );
    for (file, header, names) in [
        ("p/src/Use.antt", "from l.Gone use ◌+◌", "Gone"),
        ("p/src/Use.antt", "from l.Broken use ◌+◌", "l.Broken:"),
        (
            "p/src/Use.antt",
            "from l.Far use ◌+◌",
            "ends at `Nowhere.◌+◌` in `l`",
        ),
        (
            "p/src/Use.antt",
            "from l.Far use ◌⊙◌ as ◌+◌",
            "`l.Far` declares no `◌⊙◌`",
        ),
        ("p/src/Use.antt", "from other.M use ◌+◌", "other"),
        ("alone/Use.antt", "from l.Ops use ◌+◌", "antt-project.json"),
        ("p/src/Use.antt", "from l.Odd use ◌+◌", "module `a/b`"),
        (
            "p/src/Use.antt",
            "from Prim.Derive use ◌+◌",
            "`Prim.Derive` declares no `◌+◌`",
        ),
        (
            "p/src/Use.antt",
            "from Prim.Native.Nope use ◌+◌",
            "ships a module `Prim.Native.Nope`",
        ),
        (
            "p/src/Use.antt",
            "from Prim.Native use ◌+◌",
            "`Prim.Native.◌+◌` (line 1): that is a module's path",
        ),
        // (a glob does not show what it brings)
        (
            "p/src/Above.antt",
            "mod Broken\nfrom Broken use *",
            "the glob of `Broken` (line 2): l.Above.Broken:",
        ),
        (
            "p/src/Above.antt",
            "mod Gone\nfrom Gone use *",
            "the glob of `Gone`",
        ),
        (
            "p/src/Above.antt",
            "mod Passes\nfrom Passes use *",
            "the glob of `Passes` (line 2): l.Broken:",
        ),
    ] {
        let said = leading(&dir, file, header, "+", "*").expect_err(header);
        assert!(
            said.contains("not formatted") && said.contains(names),
            "{said}"
        );
    }
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn a_module_is_not_needed_where_the_text_can_use_no_operator_from_there() {
    let dir = project(
        "not-needed",
        &[
            ("p/antt-project.json", r#"{"name": "l"}"#),
            ("p/src/Lib.antt", "pub mod Broken\npub mod Above\n"),
            ("p/src/Broken.antt", "x = (\n"),
            ("p/src/Above/Broken.antt", "x = (\n"),
            ("p/src/Above/Passes.antt", "pub from l.Broken use ◌⊙◌\n"),
            ("alone/keep", ""),
        ],
    );
    for (file, header) in [
        ("alone/Use.antt", "from l.Ops use f"),
        ("alone/Use.antt", "from l.Ops use ◌⊙◌"),
        ("p/src/Use.antt", "from l.Broken use ◌⊙◌, ◌+◌ as ◌⊕◌"),
        ("p/src/Above.antt", "mod Passes\nfrom Passes use *"),
        // (a glob of a module that is not below the file's own brings nothing)
        ("alone/Use.antt", "from l use *"),
        ("p/src/Use.antt", "from l.Broken use *"),
        ("p/src/Above.antt", "mod Broken\nfrom l.Broken use *"),
        ("p/src/Use.antt", "from Prim.Derive use *"),
        ("p/src/Use.antt", "from Prim.Native use *"),
        ("p/src/Use.antt", "from Prim.Native.Nat use *"),
        ("p/src/Use.antt", "from Prim.Native.Nope use *"),
    ] {
        let found = leading(&dir, file, header, "+", "*");
        assert_eq!(found.as_deref(), Ok(""), "{header}");
    }
    // (a line below the header that cannot be followed)
    let late = "mod _ where\n  from l.Broken use ◌+◌\n  y : A\n";
    let found = leading(&dir, "p/src/Use.antt", late, "+", "*");
    assert_eq!(found.as_deref(), Ok("+"));
    let above = dir.join("p/src/Above.antt");
    std::fs::write(&above, "mod  Broken\npub from Broken use *\n").expect("a file");
    let status = (Command::new(common::antt_program()).arg("fmt"))
        .arg(&above)
        .status();
    assert!(status.expect("antt runs").success());
    let laid_out = std::fs::read_to_string(above).expect("a file");
    assert_eq!(laid_out, "mod Broken\npub from Broken use *\n");
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn a_file_of_another_edition_is_refused_though_it_needs_no_module() {
    let mounts = r#"{"name": "m", "mounts": {"l": "../l"}}"#;
    let dir = project(
        "edition",
        &[
            ("l/antt-project.json", r#"{"name": "l", "edition": "2"}"#),
            ("m/antt-project.json", mounts),
            ("comment/antt-project.json", "// a later form\n{}"),
        ],
    );
    std::os::unix::fs::symlink("../l/Use.antt", dir.join("m/Link.antt")).expect("a link");
    for (file, why) in [
        ("l/Use.antt", "edition \"2\""),
        ("m/Link.antt", "edition \"2\""),
        ("comment/Use.antt", "not valid JSON"),
    ] {
        let said = leading(&dir, file, "", "+", "*").expect_err(file);
        assert!(
            said.contains("not formatted") && said.contains(why),
            "{said}"
        );
    }
    assert_eq!(leading(&dir, "m/Use.antt", "", "+", "*").as_deref(), Ok(""));
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn an_operator_behind_its_module_is_known_by_its_first_part() {
    let dir = project(
        "behind",
        &[
            ("antt-project.json", r#"{"name": "l"}"#),
            ("src/Lib.antt", "pub mod Ops\npub mod Broken\npub mod Re\n"),
            (
                "src/Re.antt",
                "pub use l.Ops as Z\n\nbig : A\n\ninfix 1 big◌\npub big◌ : A\n",
            ),
            ("src/Ops.antt", OPS),
            ("src/Broken.antt", "x = (\n"),
        ],
    );
    let found = leading(&dir, "src/Use.antt", "use l.Ops", "Ops.*", "Ops.+");
