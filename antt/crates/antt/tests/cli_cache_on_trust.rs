// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a check takes from the cache it takes ON TRUST,
//! and it says so. An unchanged declaration group installed from the cache's
//! record pack has its kernel items admitted on trust, and the summary and `antt report` say so;
//! under `--no-cache` nothing is taken; and a damaged pack installs nothing.

mod common;

use std::path::{Path, PathBuf};
use std::process::Command;

fn copy_dir(from: &Path, to: &Path) {
    std::fs::create_dir_all(to).expect("mkdir");
    for e in std::fs::read_dir(from).expect("read_dir").flatten() {
        let p = e.path();
        let q = to.join(e.file_name());
        if p.is_dir() {
            copy_dir(&p, &q);
        } else {
            std::fs::copy(&p, &q).expect("copy");
        }
    }
}

struct Tree {
    dir: PathBuf,
    cache: PathBuf,
}

impl Tree {
    fn new(tag: &str) -> Tree {
        let here = Path::new(env!("CARGO_MANIFEST_DIR"));
        let base = std::env::temp_dir().join(format!("antt-on-trust-{tag}-{}", common::unique()));
        let dir = base.join("incr");
        copy_dir(&here.join("../../fixtures/surface/libraries/incr"), &dir);
        let cache = base.join("cache");
        std::fs::create_dir_all(&cache).expect("mkdir cache");
        Tree { dir, cache }
    }
    fn antt(&self, args: &[&str]) -> (i32, String, String) {
        self.antt_env(args, &[])
    }
    fn antt_env(&self, args: &[&str], env: &[(&str, &str)]) -> (i32, String, String) {
        let out = Command::new(common::antt_program())
            .args(args)
            .env_remove("ANTT_CACHE_DEBUG")
            .envs(env.iter().copied())
            .current_dir(&self.dir)
            .env("ANTT_CACHE_DIR", &self.cache)
            .env_remove("XDG_RUNTIME_DIR")
            .output()
            .expect("antt runs");
        (
            out.status.code().unwrap_or(-1),
            String::from_utf8_lossy(&out.stdout).into_owned(),
            String::from_utf8_lossy(&out.stderr).into_owned(),
        )
    }
    fn packs(&self) -> Vec<PathBuf> {
        let mut out = Vec::new();
        for e in (std::fs::read_dir(self.cache.join("records")).expect("packs")).flatten() {
            if e.file_name().to_string_lossy().ends_with(".decls.oantt") {
                out.push(e.path());
            }
        }
        out
    }
}

impl Drop for Tree {
    fn drop(&mut self) {
        if let Some(base) = self.dir.parent() {
            let _ = std::fs::remove_dir_all(base);
        }
    }
}

const TRUSTED: &str = "; from the cache ON TRUST, neither elaborated nor checked again (--no-cache checks everything): ";
const OWN: &str = " declaration group(s) of this file";

/// `antt type` and `antt nf` print for a place outside all blocks. Of a definition that stands in a `mod _` block with a parameter they say so, on stderr, since
/// inside the block the print can be refused or mean another term. The answer stays alone on stdout. Over the cache the note is the
/// last line on stderr, on a cold run and on a warm one.
#[test]
fn nf_and_type_say_that_a_blocks_definition_is_printed_for_the_top_level() {
    let t = Tree::new("top-level");
    let note = |name: &str| {
        format!(
            "src/Blocks.antt: note: this print is for another file, or a place outside every `mod` block. Under the `mod … where` line or blocks around `{name}`, leave out their parameters, at the front and as arguments of the items declared there, and write a constructor at other parameters by its whole path, or it may be refused or mean another term.\n"
        )
    };
    for cmd in ["type", "nf"] {
        for (name, in_a_block) in [
            ("above", false),
            ("inBlock", true),
            ("alsoInBlock", true),
            ("below", false),
        ] {
            let (c, out, err) = t.antt(&[cmd, "--no-cache", "src/Blocks.antt", name]);
            assert_eq!(c, 0, "{cmd} {name}: {err}");
            let expected = if in_a_block {
                note(name)
            } else {
                String::new()
            };
            assert_eq!(err, expected, "{cmd} {name}");
            assert!(!out.contains("note:"), "{cmd} {name}: {out}");
        }
    }
    let fresh = t.antt(&["type", "--no-cache", "src/Blocks.antt", "alsoInBlock"]);
    assert_eq!(fresh.1, "ℕ → ℕ → ℕ\n");
    for run in ["cold", "warm"] {
        let (c, out, err) = t.antt(&["type", "src/Blocks.antt", "alsoInBlock"]);
        assert_eq!((c, out.as_str()), (0, fresh.1.as_str()), "{run}: {err}");
        assert!(err.ends_with(&note("alsoInBlock")), "{run}: {err}");
        let (_, _, err) = t.antt(&["type", "src/Blocks.antt", "below"]);
        assert!(!err.contains("top level"), "{run}: {err}");
    }
}

/// No text can write the constant that an `unfold … in` stands for. `antt type` says so on stderr where its print shows one, as a goal does.
#[test]
fn type_says_that_the_constant_of_an_unfold_cannot_be_written() {
    let t = Tree::new("made-name");
    let text = "data N : Type 0 where\n  z : N\n\ndata P : N → Type 0 where\n  p : P z\n\none : N\none = z\n\nf : P (unfold one in one) → N\nf x = z\n";
    // (in the place of a module that nothing here uses)
    std::fs::write(t.dir.join("src/Blocks.antt"), text).expect("written");
    let (c, out, err) = t.antt(&["type", "--no-cache", "src/Blocks.antt", "f"]);
    assert_eq!((c, out.as_str()), (0, "P f.@unfold-1 → N\n"), "{err}");
    let says = "src/Blocks.antt: note: A name such as `x.@unfold-1` is the constant that an `unfold … in` stands for. No text can write that name";
    assert!(err.contains(says), "{err}");
    let (_, _, err) = t.antt(&["type", "--no-cache", "src/Blocks.antt", "one"]);
    assert!(!err.contains(says), "{err}");
}

/// Over the cache `antt type` loads what the file and the type need, and prints what it prints with no cache.
#[test]
fn type_loads_by_need_and_prints_the_same() {
    let t = Tree::new("type-by-need");
    assert_eq!(t.antt(&["check", "."]).0, 0);
    let trusted = |err: &str| {
        let before = err.split(" kernel item(s) admitted on trust").next();
        let number = before.and_then(|it| it.rsplit(' ').next()?.parse::<usize>().ok());
        number.expect("a count")
    };
    // its own, brought, reached and not named, not reached, a type, a field, derived, and none
    let names = "p g Path incr.Defs.idAt incr.Recs.taxi ℕ incr.Base.Point.px ℕ.below none Mid.g";
    for name in names.split(' ') {
        let fresh = t.antt(&["type", "--no-cache", "src/Top.antt", name]);
        let warm = t.antt(&["type", "src/Top.antt", name]);
        assert_eq!((warm.0, &warm.1), (fresh.0, &fresh.1), "{name}: {}", warm.2);
        if ["p", "g", "Path"].contains(&name) {
            let whole = t.antt(&["print", "--standalone", "src/Top.antt", name]);
            assert!(trusted(&warm.2) < trusted(&whole.2), "{name}: {}", warm.2);
        } else if warm.0 != 0 {
            assert_eq!(warm.2, fresh.2, "{name}");
        }
    }
}

/// Over the cache `antt nf` loads what the file needs and the bodies to which the name leads, and prints what it prints with no cache.
#[test]
fn nf_loads_by_need_and_prints_the_same() {
    let t = Tree::new("nf-by-need");
    let n = "pub data N : Type 0 where\n  z : N\n  s : N → N\n\npub idle : N\nidle = z\n\npub B : Type 0\nB = N\n\npub data K : Type 0 where\n  k : B → K\n\n";
    let low = format!("{n}one : N\none = s z\n\npub two : N\nunfolding one\ntwo = s one\n");
    let mid =
        "from incr.Low use N, s, two\n\nthree : N\nthree = s two\n\npub four : N\nfour = s three\n";
    let up = "use incr.Base\nfrom incr.Low use N, K, s\nfrom incr.High use four\n\nfive : N\nfive = s four\n\nabbrev six : N\nsix = s five\n";
    let root = std::fs::read_to_string(t.dir.join("src/Lib.antt")).expect("the root");
    let root = format!("mod Low\nmod High\nmod Up\n{root}");
    for (file, text) in [("Low", &*low), ("High", mid), ("Up", up), ("Lib", &root)] {
        common::write(t.dir.join(format!("src/{file}.antt")), text).expect("written");
    }
    assert_eq!(t.antt(&["check", "."]).0, 0);
    // its own, brought, not brought, private, a type, derived, and none
    let names = "five six four incr.Low.two incr.Low.idle incr.High.three N K.below none";
    for (name, flag) in names
        .split(' ')
        .flat_map(|it| [(it, "--whole"), (it, "--proofs")])
    {
        let fresh = t.antt(&["nf", flag, "--no-cache", "src/Up.antt", name]);
        let told = [("ANTT_CACHE_DEBUG", "1")];
        let warm = t.antt_env(&["nf", flag, "src/Up.antt", name], &told);
        assert_eq!((warm.0, &warm.1), (fresh.0, &fresh.1), "{name}: {}", warm.2);
        let loads = warm.2.lines().filter(|it| it.contains(" all told: "));
        let by_need = loads.map(|it| it.contains(" loaded whole: 0 modules, "));
        if ["five", "six", "four", "incr.Low.two", "K.below", "none"].contains(&name) {
            assert_eq!(Vec::from_iter(by_need), [true], "{name}: {}", warm.2);
        }
    }
    let six = t.antt(&["nf", "src/Up.antt", "six"]).1;
    assert_eq!(six.matches('s').count(), 6, "{six}");
    // imports that are elaborated on threads
    std::fs::remove_dir_all(&t.cache).expect("removed");
    let cold = ["nf", "-j", "4", "src/Up.antt", "six"];
    let (_, out, err) = t.antt_env(&cold, &[("ANTT_CACHE_DEBUG", "1")]);
    assert_eq!(out, six);
    let mut loads = err.lines().filter(|it| it.contains(" all told: "));
    assert!(
        loads.all(|it| it.contains(" loaded whole: 0 modules, ")),
        "{err}"
    );
}

/// A child or a qualifier is named like a mounted library, and only the path that is asked leads below either: the name is what the file's end reads, over the cache and without it.
#[test]
fn a_name_with_two_readings_has_one_answer() {
    let t = Tree::new("two-readings");
    let n = "pub data N : Type 0 where\n  z : N\n  s : N → N\n\npub data D : Type 0 where\n  d : D\n\npub v : N\nv = z\n\npub w : N\nw = z\n\npub x : N\nx = z\n";
    let its = "use package.q.M as L\npub from top.Low use y as x\n\npub data D : Type 0 where\n  e : D → D\n\npub v : L.N → L.N\nv n = L.w\n\npub w : L.N → L.N\nw n = L.w\n";
    let low = "use package.q.M as L\n\npub y : L.N → L.N\ny n = L.x\n";
    for (file, text) in [
        ("q/antt-project.json", r#"{"name":"q"}"#),
        ("q/src/Lib.antt", "pub mod M\n"),
        ("q/src/M.antt", n),
        (
            "top/antt-project.json",
            r#"{"name":"top","mounts":{"q":"../q"}}"#,
        ),
        (
            "top/src/Lib.antt",
            "pub mod q\nmod Fake\nmod Low\nmod T\nmod U\n",
        ),
        ("top/src/q.antt", "pub mod M\n"),
        ("top/src/q/M.antt", its),
        ("top/src/Fake.antt", "pub mod M\n"),
        ("top/src/Fake/M.antt", its),
        ("top/src/Low.antt", low),
        ("top/src/T.antt", "use top.q\n\nt : Type 1\nt = Type 0\n"),
        (
            "top/src/U.antt",
            "use top.Fake as q\n\nt : Type 1\nt = Type 0\n",
        ),
    ] {
        let file = t.dir.join(file);
        std::fs::create_dir_all(file.parent().expect("a folder")).expect("made");
        common::write(file, text).expect("written");
    }
    assert_eq!(t.antt(&["check", "top"]).0, 0);
    for file in ["top/src/T.antt", "top/src/U.antt"] {
        for flags in [&[][..], &["--no-cache"]] {
            let says = |cmd, name| t.antt(&[&[cmd, file, name], flags].concat()).1;
            for name in ["q.M.v", "q.M.w", "q.M.x"] {
                assert_eq!(says("nf", name), "λ n. package.q.M.z\n", "{file} {name}");
                assert!(says("type", name).contains(" → "), "{file} {name}");
            }
            assert!(says("nf", "q.M.D.below").contains(".e "), "{file}");
            assert!(says("print", "q.M.D").starts_with("data \"top."), "{file}");
        }
    }
}

/// The bodies of a long chain of abstract definitions come one after another, and what was walked for one is not walked again.
#[test]
fn nf_walks_a_chain_of_bodies_once() {
    let t = Tree::new("nf-chain");
    let link = |i| format!("pub f{} : N\nf{0} = f{i}\n\n", i + 1);
    let named = |i| format!("abbrev g{i} : N\ng{i} = f{i}\n\n");
    let low = String::from_iter((0..6000).map(link));
    let low = format!("pub data N : Type 0 where\n  z y : N\n\npub f0 : N\nf0 = z\n\n{low}");
    let names = String::from_iter((0..=6000).map(|i| format!(", f{i}")));
    let up = String::from_iter((0..=6000).map(named));
    let up = format!("from incr.Low use N{names}\n\n{up}");
    for (file, text) in [("Low", &*low), ("Up", &up), ("Lib", "mod Low\nmod Up\n")] {
        common::write(t.dir.join(format!("src/{file}.antt")), text).expect("written");
    }
    let timed = |cmd| {
        let began = std::time::Instant::now();
        let (code, out, err) = t.antt(&[cmd, "src/Up.antt", "g6000"]);
        assert_eq!(code, 0, "{err}");
        (began.elapsed(), out)
    };
    assert_eq!(timed("nf").1, "incr.Low.z\n");
    let [checks, computes] = ["type", "nf"].map(|cmd| timed(cmd).0.min(timed(cmd).0));
    assert!(
        computes < 2 * checks,
        "[needs a calm machine] {computes:?}, {checks:?}"
    );
}

/// Over the cache `antt print` of a data type or a record loads by need, by its own name or its whole path.
#[test]
fn the_print_of_a_type_loads_by_need() {
    let t = Tree::new("print-by-need");
    assert_eq!(t.antt(&["check", "."]).0, 0);
    for (file, name) in [
        ("src/Top.antt", "incr.Base.ℕ"),
        ("src/Top.antt", "incr.Base.Point"),
        ("src/Shapes.antt", "Vec"),
        ("src/Shapes.antt", "Outer"),
    ] {
        let fresh = t.antt(&["print", "--no-cache", file, name]);
        let warm = t.antt_env(&["print", file, name], &[("ANTT_CACHE_DEBUG", "1")]);
        assert_eq!((warm.0, &warm.1), (0, &fresh.1), "{name}: {}", warm.2);
        let loads = warm.2.lines().filter(|it| it.contains(" all told: "));
        let by_need = loads.map(|it| it.contains(" loaded whole: 0 modules, "));
        assert_eq!(Vec::from_iter(by_need), [true], "{name}: {}", warm.2);
    }
}

#[test]
fn nf_and_type_say_what_their_answer_rests_on() {
    let t = Tree::new("rests-on");
    let note = |things: &[&str]| {
        format!(
            "src/Top.antt: note: this answer rests on {} (`antt report` has more, under `trust`)\n",
            things.join("; ")
        )
    };
    // over an empty cache the run does all the work itself
    assert_eq!(t.antt(&["nf", "src/Top.antt", "p", "--proofs"]).2, "");
    let asked = [("nf", &["p", "--proofs"][..]), ("type", &["p"])];
    let answers = asked.map(|(cmd, of)| {
        t.antt(&[&[cmd, "--no-cache", "src/Top.antt"], of].concat())
            .1
    });
    // a run's flags, and which of the three things its note names
    let runs: [(&[&str], [bool; 3]); 4] = [
        (&["--no-cache"], [false, false, false]),
        (&[], [true, false, true]),
        (
            &["--no-cache", "--allow-native-ext", "nat"],
            [false, true, false],
        ),
        (&["--allow-native-ext", "nat"], [true, true, true]),
    ];
    for (flags, names) in runs {
        let run = |cmd: &str, name: &[&str]| {
            let (c, out, err) = t.antt(&[&[cmd], flags, &["src/Top.antt"], name].concat());
            assert_eq!(c, 0, "{cmd} {flags:?}: {err}");
            (out, err)
        };
        // (fills the cache, for the runs that read it)
        run("check", &[]);
        // the numbers are `antt report`'s for the same flags and cache
        let report: serde_json::Value = serde_json::from_str(&run("report", &[]).0).expect("JSON");
        let trust = &report["trust"];
        let len = |list: &str| trust[list].as_array().map_or(0, Vec::len);
        let items = len("on_trust") as u64 + trust["on_trust_elsewhere"].as_u64().expect("a count");
        for ((cmd, of), answer) in asked.iter().zip(&answers) {
            let things = [
                format!("{items} kernel item(s) admitted on trust, from the cache"),
                "1 native extension(s) enabled (--allow-native-ext, or the project file)"
                    .to_string(),
                format!(
                    "{} module(s) whose elaboration came from the cache (--no-cache elaborates and checks them afresh)",
                    len("elaboration_from_cache")
                ),
            ];
            let named: Vec<&str> = (things.iter().zip(names))
                .filter_map(|(thing, named)| named.then_some(thing.as_str()))
                .collect();
            assert_eq!(trust["clean"], named.is_empty(), "{flags:?}: {trust}");
            let said = match named.is_empty() {
                true => String::new(),
                false => note(&named),
            };
            assert_eq!(run(cmd, of), (answer.clone(), said), "{cmd} {flags:?}");
        }
    }
    // Mid edited: it and Top above it are elaborated, Base and Defs below it come from the cache
    let mid = t.dir.join("src/Mid.antt");
    let text = std::fs::read_to_string(&mid).expect("Mid");
    assert!(text.contains("g = double one"));
    common::write(&mid, text.replace("g = double one", "g = suc one")).expect("written");
    let said = t.antt(&["nf", "src/Top.antt", "p", "--proofs"]).2;
    let (items, _) = (said.strip_prefix("src/Top.antt: note: this answer rests on "))
        .and_then(|rest| rest.split_once(' '))
        .unwrap_or_else(|| panic!("{said}"));
    assert!(items.parse::<u64>().is_ok_and(|n| n > 0), "{said}");
    assert_eq!(
        said,
        note(&[
            &format!("{items} kernel item(s) admitted on trust, from the cache"),
            "3 module(s) whose elaboration came from the cache (--no-cache elaborates and checks them afresh)"
        ])
    );
    // a reader that takes none of the answer still gets the note
    let full = std::fs::File::options().write(true).open("/dev/full");
    let out = Command::new(common::antt_program())
        .args(["nf", "src/Top.antt", "p"])
        .current_dir(&t.dir)
        .env("ANTT_CACHE_DIR", &t.cache)
        .stdout(full.expect("/dev/full"))
        .output()
        .expect("antt runs");
    let said = String::from_utf8_lossy(&out.stderr);
    assert!(
        said.contains("src/Top.antt: note: this answer rests on "),
        "{said}"
    );
}

/// `antt report FILE` opens the imports by need, as `antt check FILE` does. It says what a run from source says, but for how things came in, and it leaves the files that the check leaves.
#[test]
fn a_report_opens_the_imports_by_need() {
    fn strip(v: &mut serde_json::Value) {
        match v {
            serde_json::Value::Object(o) => {
                for k in [
                    "origin",
                    "elaborated_this_run",
                    "kernel_checked",
                    "reused_declarations",
                    "clean",
