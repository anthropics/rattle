// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The command line over a library (docs/packaging.md §2.2): `antt check` resolves a file's
//! imports through the project file ABOVE it — found from a relative path and a working directory
//! inside the library, not only from absolute paths — reports imported modules' own errors in
//! their files, and exits 1 when an import cycle passes through the file it was given. These go through the real file
//! system and the built binary, which the in-process tests (`antt-elab`'s `tests/modules.rs`) do not.

mod common;

use common::{LibSummary, lib_summary, own};
use std::path::PathBuf;
use std::process::Command;

fn basic() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../fixtures/surface/libraries/basic")
}

#[test]
fn check_finds_the_project_file_from_inside_the_library() {
    // cwd = …/basic/src/App, argument relative: the project file is two directories UP from cwd
    let out = Command::new(common::antt_program())
        .env(
            "ANTT_CACHE_DIR",
            // (a fresh, private artifact cache per command, under cargo's target tmp dir: the
            // test neither reads another build's artifacts nor depends on which test ran first)
            option_env!("CARGO_TARGET_TMPDIR")
                .map_or_else(std::env::temp_dir, std::path::PathBuf::from)
                .join(format!("antt-test-cache-{}", common::unique())),
        )
        .current_dir(basic().join("src/App"))
        .args(["check", "Main.antt"])
        .output()
        .expect("antt runs");
    let err = String::from_utf8_lossy(&out.stderr);
    assert_eq!(
        out.status.code(),
        Some(0),
        "{err}\n{}",
        String::from_utf8_lossy(&out.stdout)
    );
    assert!(err.contains("1 declaration(s) admitted"), "{err}");
    // and from the library root with a relative path below it
    let out = Command::new(common::antt_program())
        .env(
            "ANTT_CACHE_DIR",
            // (a fresh, private artifact cache per command, under cargo's target tmp dir: the
            // test neither reads another build's artifacts nor depends on which test ran first)
            option_env!("CARGO_TARGET_TMPDIR")
                .map_or_else(std::env::temp_dir, std::path::PathBuf::from)
                .join(format!("antt-test-cache-{}", common::unique())),
        )
        .current_dir(basic())
        .args(["check", "src/App/Hidden.antt"])
        .output()
        .expect("antt runs");
    assert_eq!(out.status.code(), Some(1));
    let said = String::from_utf8_lossy(&out.stdout);
    assert!(
        said.contains("has no `step` that can be named from here: it is private to"),
        "{said}"
    );
}

#[test]
fn a_cycle_through_the_checked_file_is_located() {
    // a two-file cycle through the file given: B's import of A is the cycle, A's import of B then
    // says B has errors; A is not read a second time as its own dependency
    let dir = std::env::temp_dir().join(format!("antt-cycle-{}", std::process::id()));
    std::fs::create_dir_all(dir.join("src")).unwrap();
    common::write(dir.join("antt-project.json"), r#"{"name":"c"}"#).unwrap();
    common::write(
        dir.join("src/A.antt"),
        "use c.B\nabbrev pub a : Type 1\na = Type 0\n",
    )
    .unwrap();
    common::write(
        dir.join("src/B.antt"),
        "use c.A\nabbrev pub b : Type 1\nb = Type 0\n",
    )
    .unwrap();
    let out = Command::new(common::antt_program())
        .env(
            "ANTT_CACHE_DIR",
            // (a fresh, private artifact cache per command, under cargo's target tmp dir: the
            // test neither reads another build's artifacts nor depends on which test ran first)
            option_env!("CARGO_TARGET_TMPDIR")
                .map_or_else(std::env::temp_dir, std::path::PathBuf::from)
                .join(format!("antt-test-cache-{}", common::unique())),
        )
        .args(["check"])
        .arg(dir.join("src/A.antt"))
        .output()
        .expect("antt runs");
    assert_eq!(out.status.code(), Some(1));
    let (stdout, stderr) = (
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
    assert!(
        stdout.contains("B.antt:1:5: Scope: module `c.A`: import cycle: c.A → c.B → c.A"),
        "{stdout}"
    );
    assert!(
        stdout.contains("A.antt:1:5: Scope: module `c.B`: has errors"),
        "{stdout}"
    );
    assert!(
        !stderr.contains("module `c.A` (imported)"),
        "A must not be its own import: {stderr}"
    );
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn a_library_file_named_prim_is_refused_as_a_module() {
    // `Prim` is the built-in prelude's name, open in every file: a library's `src/Prim.antt` (or
    // anything below `src/Prim/`) could never be imported — `use Prim.…` reads the prelude —
    // so it is refused at its top instead of checked silently, and an import that looked for a
    // user module of that name is told why it found the prelude
    let dir = std::env::temp_dir().join(format!("antt-prim-{}", std::process::id()));
    std::fs::create_dir_all(dir.join("src/Prim")).unwrap();
    common::write(dir.join("antt-project.json"), r#"{"name":"p"}"#).unwrap();
    common::write(
        dir.join("src/Prim.antt"),
        "pub data U : Type 0 where\n  u : U\n",
    )
    .unwrap();
    common::write(
        dir.join("src/Prim/Sub.antt"),
        "data W : Type 0 where\n  w : W\n",
    )
    .unwrap();
    common::write(
        dir.join("src/UseIt.antt"),
        "from Prim use U\nabbrev pub x : U\nx = u\n",
    )
    .unwrap();
    let run = |file: &str| {
        let out = Command::new(common::antt_program())
            .env(
                "ANTT_CACHE_DIR",
                // (a fresh, private artifact cache per command, under cargo's target tmp dir: the
                // test neither reads another build's artifacts nor depends on which test ran first)
                option_env!("CARGO_TARGET_TMPDIR")
                    .map_or_else(std::env::temp_dir, std::path::PathBuf::from)
                    .join(format!("antt-test-cache-{}", common::unique())),
            )
            .args(["check"])
            .arg(dir.join(file))
            .output()
            .expect("antt runs");
        (
            out.status.code(),
            String::from_utf8_lossy(&out.stdout).to_string(),
        )
    };
    let (code, stdout) = run("src/Prim.antt");
    assert_eq!(code, Some(2), "{stdout}");
    assert!(
        stdout.contains("Prim.antt:1:1: NoModule: this file lies under library `p`'s `src/` as module `Prim`, which is not a usable module name"),
        "{stdout}"
    );
    let (code, stdout) = run("src/Prim/Sub.antt");
    assert_eq!(code, Some(2), "{stdout}");
    assert!(
        stdout.contains("as module `Prim.Sub`, which is not a usable module name"),
        "{stdout}"
    );
    let (code, stdout) = run("src/UseIt.antt");
    assert_eq!(code, Some(1), "{stdout}");
    assert!(
        stdout.contains(
            "module `Prim` has no `U` that can be named from here (`Prim` is the built-in prelude"
        ),
        "{stdout}"
    );
    let _ = std::fs::remove_dir_all(&dir);
}

/// One name, one thing, on the real file system. A module whose header says `mod T` cannot also
/// declare a data type `T`, and one whose header says `mod P` cannot declare a record `P`. So no
/// module stands under a data type's name, where the names that antt makes for the type stand (`K.T.ap_c`). The
/// verdict and the sentence are the same whichever file imports the two in whichever order, over an empty cache and
/// over the cache that the other order has filled. A folder named like the data type is no bar while no `mod` line
/// names it: here it holds other files and a core text (`x.core.antt` is no module of a library). The headers are
/// what is tested, so they are written by hand.
#[test]
fn a_type_named_like_a_child_module_has_one_verdict_whatever_the_order_and_the_cache() {
    let dir = std::env::temp_dir().join(format!("antt-one-name-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    for d in ["src/K/T/∂", "src/M", "src/Free/T/empty"] {
        std::fs::create_dir_all(dir.join(d)).unwrap();
    }
    let types = "data U : Type 0 where\n  u : U\ndata T : Type 0 where\n  c : (f : U) → T\n";
    let root =
        "pub mod K\npub mod K1\npub mod K2\npub mod M\npub mod M1\npub mod M2\npub mod Free\n";
    for (file, text) in [
        ("antt-project.json", r#"{"name":"p"}"#.to_string()),
        ("src/Lib.antt", root.to_string()),
        ("src/K.antt", format!("pub mod T\n{types}")),
        ("src/K/T.antt", "pub mod ∂\n".to_string()),
        ("src/K/T/∂.antt", "pub mod c\n".to_string()),
        (
            "src/K/T/∂/c.antt",
            "abbrev f : Type 1\nf = Type 0\n".to_string(),
        ),
        ("src/K1.antt", "use p.K\nuse p.K.T.∂.c\n".to_string()),
        ("src/K2.antt", "use p.K.T.∂.c\nuse p.K\n".to_string()),
        (
            "src/M.antt",
            "pub mod P\nrecord P : Type 1 where\n  encode : Type 0\n".to_string(),
        ),
        (
            "src/M/P.antt",
            "abbrev encode : Type 1\nencode = Type 0\n".to_string(),
        ),
        ("src/M1.antt", "use p.M\nuse p.M.P\n".to_string()),
        ("src/M2.antt", "use p.M.P\nuse p.M\n".to_string()),
        ("src/Free.antt", types.to_string()),
        ("src/Free/T/empty/notes.txt", "no module here\n".to_string()),
        (
            "src/Free/T/x.core.antt",
            "x : Type 1\nx = Type 0\n".to_string(),
        ),
    ] {
        std::fs::write(dir.join(file), text).unwrap();
    }
    let run = |cache: &str, file: &str| {
        let out = Command::new(common::antt_program())
            .env("ANTT_CACHE_DIR", dir.join(cache))
            .args(["check"])
            .arg(dir.join(file))
            .output()
            .expect("antt runs");
        let said = String::from_utf8_lossy(&out.stdout).to_string();
        (
            out.status.code(),
            said + &String::from_utf8_lossy(&out.stderr),
        )
    };
    // (`⋯`: what stands between the kind and the words depends on how long the line is)
    let k = "K.antt:4:6: Scope: ⋯`T` is already a name of this module (a `mod` line declares a child module of that name)";
    let m = "Scope: ⋯`P` is already a name of this module (a `mod` line declares a child module of that name)";
    for (says, files) in [
        (k, ["src/K.antt", "src/K1.antt", "src/K2.antt"]),
        (m, ["src/M.antt", "src/M1.antt", "src/M2.antt"]),
    ] {
        // each over a cache of its own; then all over one cache, forward and backward
        for (n, file) in files.iter().enumerate() {
            let (code, said) = run(&format!("cold-{n}-{}", files[0].len()), file);
            assert_eq!(code, Some(1), "{file}: {said}");
            assert!(
                says.split('⋯').all(|part| said.contains(part)),
                "{file}: {said}"
            );
            assert!(
                !said.contains("Internal") && !said.contains("part-way"),
                "{file}: {said}"
            );
        }
        for file in files.iter().chain(files.iter().rev()) {
            let (code, said) = run("shared", file);
            assert_eq!(code, Some(1), "{file}, warm: {said}");
            assert!(
                says.split('⋯').all(|part| said.contains(part)),
                "{file}, warm: {said}"
            );
            assert!(
                !said.contains("Internal") && !said.contains("part-way"),
                "{file}, warm: {said}"
            );
        }
    }
    // a link to a folder of modules, named like the data type, is no bar either: no `mod` line names it (a check of
    // the whole library refuses the link itself: the test below)
    #[cfg(unix)]
    {
        use std::os::unix::fs::symlink;
        std::fs::create_dir_all(dir.join("src/Z")).unwrap();
        std::fs::create_dir_all(dir.join("src/L")).unwrap();
        std::fs::write(
            dir.join("src/Lib.antt"),
            format!("{root}pub mod Z\npub mod L\n"),
        )
        .unwrap();
        std::fs::write(dir.join("src/Z.antt"), "pub mod X\n").unwrap();
        std::fs::write(dir.join("src/Z/X.antt"), "abbrev x : Type 1\nx = Type 0\n").unwrap();
        std::fs::write(dir.join("src/L.antt"), types).unwrap();
        symlink("../Z", dir.join("src/L/T")).unwrap();
        let (code, said) = run("linked", "src/L.antt");
        assert_eq!(code, Some(0), "{said}");
        symlink("..", dir.join("src/Free/T/up")).unwrap();
        symlink("..", dir.join("src/Free/T/again")).unwrap();
        symlink(".", dir.join("src/Free/T/empty/here")).unwrap();
    }
    let (code, said) = run("free", "src/Free.antt");
    assert_eq!(code, Some(0), "{said}");
    let _ = std::fs::remove_dir_all(&dir);
}

/// That rule takes nothing from the cache: a module that was checked, accepted and cached is refused by the next, warm,
/// run once its header declares a child module named like one of its data types, and accepted again once
/// the line is gone.
#[test]
fn a_child_module_declared_beside_a_cached_modules_data_type_is_seen_by_a_warm_run() {
    let dir = std::env::temp_dir().join(format!("antt-one-name-warm-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(dir.join("src/C")).unwrap();
    let c = "data U : Type 0 where\n  u : U\ndata T : Type 0 where\n  c : (f : U) → T\n";
    for (file, text) in [
        ("antt-project.json", r#"{"name":"p"}"#),
        ("src/Lib.antt", "pub mod C\npub mod Top\n"),
        ("src/C.antt", c),
        ("src/Top.antt", "use p.C\n"),
    ] {
        std::fs::write(dir.join(file), text).unwrap();
    }
    let run = |what: &str| {
        let out = Command::new(common::antt_program())
            .env("ANTT_CACHE_DIR", dir.join("cache"))
            .args(["check"])
            .arg(dir.join(what))
            .output()
            .expect("antt runs");
        let said = String::from_utf8_lossy(&out.stdout).to_string();
        (
            out.status.code(),
            said + &String::from_utf8_lossy(&out.stderr),
        )
    };
    let accepted = |when: &str| {
        for what in ["", "src/Top.antt"] {
            let (code, said) = run(what);
            assert_eq!(code, Some(0), "{when}, {what}: {said}");
        }
    };
    let refused = |when: &str| {
        for what in ["", "src/Top.antt", ""] {
            let (code, said) = run(what);
            assert_eq!(code, Some(1), "{when}, {what}: {said}");
            assert!(
                said.contains("`T` is already a name of this module (a `mod` line declares a child module of that name)"),
                "{when}, {what}: {said}"
            );
        }
    };
    accepted("at first");
    for line in ["mod T\n", "pub mod T\n"] {
        std::fs::write(dir.join("src/C/T.antt"), "abbrev f : Type 1\nf = Type 0\n").unwrap();
        std::fs::write(dir.join("src/C.antt"), format!("{line}{c}")).unwrap();
        refused(line);
        std::fs::remove_file(dir.join("src/C/T.antt")).unwrap();
        std::fs::write(dir.join("src/C.antt"), c).unwrap();
        accepted(line);
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// A module's file stands at its real place under its source root (docs/packaging.md §2.2). What only
/// looks like part of the library is refused aloud, by a check of the library and by an import alike: a
/// symbolic link that leads to anything but a file, and whatever is named `Thm.antt` and is no file. So
/// a library is not reported accepted while a module that an import could name goes unchecked, no
/// file has any number of names, and nothing waits on a FIFO. A link to a regular file is the module
/// its own place names, for the library's check, for a check by its path and for an import. (The headers are
/// written by hand. Each import has every `mod` line that it could ask for, so that the link alone is in its way.)
#[cfg(unix)]
#[test]
fn what_only_looks_like_part_of_a_library_is_refused_aloud() {
    use std::os::unix::fs::symlink;
    let dir = std::env::temp_dir().join(format!("antt-links-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    for d in ["p/src/Z", "p/src/L", "ext/LL"] {
        std::fs::create_dir_all(dir.join(d)).unwrap();
    }
    let one = "abbrev pub x : Type 1\nx = Type 0\n";
    let data_t = "data T : Type 0 where\n  c : T\n";
    let plain_l = "l : Type 1\nl = Type 0\n";
    for (file, text) in [
        ("p/antt-project.json", r#"{"name":"p"}"#),
        ("p/src/Z.antt", "pub mod X\npub mod D\n"),
        ("p/src/Z/X.antt", one),
        ("p/src/Z/D.antt", data_t),
        ("p/src/L.antt", plain_l),
        ("p/src/Top.antt", ""),
        ("ext/Bad.antt", "abbrev bad : Type 0\nbad = Type 0\n"),
        (
            "ext/Good.antt",
            "use p.Z.X\nabbrev pub x : Type 1\nx = X.x\n",
        ),
        ("ext/Parent.antt", "pub mod T\n"),
        ("ext/LL/T.antt", one),
    ] {
        std::fs::write(dir.join(file), text).unwrap();
    }
    let src = dir.join("p/src");
    let fresh = std::cell::Cell::new(0);
    // (under a deadline: a run that waits for ever fails this test, and does not hang the gate)
    let antt = |cache: &str, args: &[&str], what: &str| {
        let mut child = Command::new(common::antt_program())
            .env("ANTT_CACHE_DIR", dir.join(cache))
            .current_dir(dir.join("p"))
            .args(args)
            .arg(what)
            .stdout(std::process::Stdio::piped())
            .stderr(std::process::Stdio::piped())
            .spawn()
            .expect("antt runs");
        let started = std::time::Instant::now();
        while child.try_wait().expect("waited for").is_none() {
            if started.elapsed() > std::time::Duration::from_secs(120) {
                let _ = child.kill();
                panic!("antt {args:?} {what} had not ended after two minutes");
            }
            std::thread::sleep(std::time::Duration::from_millis(20));
        }
        let out = child.wait_with_output().expect("its output");
        let said = String::from_utf8_lossy(&out.stdout).to_string();
        (
            out.status.code(),
            said + &String::from_utf8_lossy(&out.stderr),
        )
    };
    let run = |what: &str| {
        fresh.set(fresh.get() + 1);
        antt(&format!("cache-{}", fresh.get()), &["check"], what)
    };
    let module = |file: &str, text: &str| std::fs::write(src.join(file), text).unwrap();
    let top = |text: &str| module("Top.antt", text);
    // the root's header: `Z`, `L`, `Top`, and these
    let root_with = |more: &[&str]| {
        let lines = ["Z", "L", "Top"].iter().chain(more);
        let lines: Vec<String> = lines.map(|m| format!("pub mod {m}\n")).collect();
        module("Lib.antt", &lines.concat());
    };
    root_with(&[]);
    let not_read = "a source root that holds a symbolic link to anything but a file, or something named like a module that is no file, is not read";
    let through = "a symbolic link: no folder of modules is a link";
    assert_eq!(run(".").0, Some(0));
    // a link to a folder outside the root, with a module in it that is rejected
    symlink("../../ext", src.join("Out")).unwrap();
    let (code, said) = run(".");
    assert_eq!(code, Some(2), "{said}");
    assert!(
        said.contains(not_read) && said.contains("`Out` is a symbolic link to a folder"),
        "{said}"
    );
    root_with(&["Out"]);
    module("Out.antt", "pub mod Bad\n");
    top("use p.Out.Bad\n");
    let (code, said) = run("src/Top.antt");
    assert_eq!(code, Some(1), "{said}");
    assert!(
        said.contains("module `p.Out.Bad`: its file would be reached through")
            && said.contains(through),
        "{said}"
    );
    std::fs::remove_file(src.join("Out")).unwrap();
    std::fs::remove_file(src.join("Out.antt")).unwrap();
    root_with(&[]);
    // a link to a folder of the library itself, below the top; one that leads back up
    for (link, to, beside, import, shown) in [
        (
            "L/T",
            "../Z",
            ("L/T.antt", "pub mod X\n"),
            "L.T.X",
            "in L: `T` is a symbolic link to a folder",
        ),
        (
            "L/up",
            "..",
            ("L/up.antt", "pub mod L\n"),
            "L.up.L.up.Z.X",
            "in L: `up` is a symbolic link to a folder",
        ),
    ] {
        symlink(to, src.join(link)).unwrap();
        let child = link.strip_prefix("L/").unwrap();
        module("L.antt", &format!("pub mod {child}\n{plain_l}"));
        module(beside.0, beside.1);
        top(&format!("use p.{import}\n"));
        let (code, said) = run("src/Top.antt");
        assert_eq!(code, Some(1), "{link}: {said}");
        assert!(said.contains(through), "{link}: {said}");
        // (by its real name it is imported as ever, link or no link beside it)
        top("use p.Z.X\nabbrev pub y : Type 1\ny = X.x\n");
        assert_eq!(run("src/Top.antt").0, Some(0), "{link}");
        let (code, said) = run(".");
        assert_eq!(code, Some(2), "{link}: {said}");
        assert!(said.contains(shown), "{link}: {said}");
        std::fs::remove_file(src.join(link)).unwrap();
        std::fs::remove_file(src.join(beside.0)).unwrap();
        module("L.antt", plain_l);
    }
    // the folder beside a module is itself the link: `L` has no `mod` line for what is behind it, so that is no bar
    // to a data type `T` of `L`, over the cache of a run before the link came and over an empty one
    std::fs::remove_dir(src.join("L")).unwrap();
    module("L.antt", data_t);
    top("use p.L\n");
    assert_eq!(antt("kept", &["check"], "src/Top.antt").0, Some(0));
    symlink("../../ext/LL", src.join("L")).unwrap();
    for (cache, what) in [
        ("kept", "src/Top.antt"),
        ("empty", "src/Top.antt"),
        ("empty-2", "src/L.antt"),
    ] {
        let (code, said) = antt(cache, &["check"], what);
        assert_eq!(code, Some(0), "{cache}, {what}: {said}");
    }
    // (and with the line no import reaches it)
    module("L.antt", "pub mod T\n");
    top("use p.L.T\n");
    let (code, said) = run("src/Top.antt");
    assert!(code == Some(1) && said.contains(through), "{said}");
    std::fs::remove_file(src.join("L")).unwrap();
    module("L.antt", plain_l);
    // what leads to no file, whatever its name; what is named like a module and is no file
    let fifo = |p: &std::path::Path| {
        let made = Command::new("mkfifo").arg(p).status().expect("mkfifo runs");
        assert!(made.success());
    };
    type Make<'a> = &'a dyn Fn(&std::path::Path);
    let dangling: Make = &|p| symlink("nowhere", p).unwrap();
    let to_itself: Make = &|p| symlink(p.file_name().unwrap(), p).unwrap();
    let folder: Make = &|p| std::fs::create_dir(p).unwrap();
    let no_file = "is a symbolic link that leads to no file";
    root_with(&["Thm"]);
    for (name, make, is) in [
        ("Thm.antt", dangling, no_file),
        ("Thm.antt", to_itself, no_file),
        ("notes", dangling, no_file),
        (
            "Thm.antt",
            &fifo as Make,
            "is no regular file (a FIFO, a socket or a device)",
        ),
        ("Thm.antt", folder, "is a folder"),
    ] {
        make(&src.join(name));
        top("use p.Thm\n");
        let (code, said) = run("src/Top.antt");
        assert_eq!(code, Some(1), "{name}: {said}");
        if name == "Thm.antt" {
            assert!(
                said.contains("module `p.Thm`: ") && said.contains(&format!("Thm.antt {is}")),
                "{said}"
            );
        }
        let (code, said) = run(".");
        assert_eq!(code, Some(2), "{name}: {said}");
        assert!(
            said.contains(not_read) && said.contains(&format!("`{name}` {is}")),
            "{said}"
        );
        let entry = src.join(name);
        std::fs::remove_file(&entry)
            .or_else(|_| std::fs::remove_dir(&entry))
            .unwrap();
    }
    // a link to a regular file is the module its place names, wherever it leads (its target imports
    // a module of this library, which only a module of this library can)
    root_with(&["A"]);
    symlink("../../ext/Good.antt", src.join("A.antt")).unwrap();
    top("use p.A\nabbrev pub y : Type 1\ny = A.x\n");
    assert_eq!(run("src/Top.antt").0, Some(0));
    assert_eq!(run("src/A.antt").0, Some(0));
    // (given by its bare name from inside the root, too)
    let bare = Command::new(common::antt_program())
