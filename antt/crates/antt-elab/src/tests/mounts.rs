// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Libraries that are mounted at paths for the texts of a library ([`crate::project::Mount`]).

use crate::artifact::Validity;
use crate::project::{Library, Mount, Project};
use crate::session::{
    Cache, CheckOptions, CheckedFile, LibraryChecked, check_library, check_project,
};

const LIBRARIES: [(&str, &[usize]); 13] = [
    ("R", &[]),
    ("c-specs", &[0]),
    ("c-proofs", &[0, 1]),
    ("c-face", &[1, 2]),
    ("d", &[3, 0]),
    ("l_x", &[]),
    ("e", &[3, 5]),
    ("g", &[3, 1, 2]),
    ("h", &[7, 1]),
    ("k", &[7, 2]),
    ("m", &[8]),
    ("n", &[1]),
    ("f", &[0, 3, 1, 2]),
];

/// The project of `libraries`, each by its name, which is its folder's under `dir`, and its dependencies.
fn project_of(dir: &std::path::Path, libraries: &[(&str, &[usize])]) -> Project {
    let each =
        |&(name, deps): &(&str, &[usize])| Library::of_files(name, dir.join(name), deps.to_vec());
    Project {
        file: dir.join("antt-project.json"),
        libraries: libraries.iter().map(each).collect(),
        native_extensions: Vec::new(),
        axioms: Vec::new(),
        mounts: Vec::new(),
        unread: Vec::new(),
    }
}

const MOUNTS: [(&str, &str, &str); 21] = [
    ("n", "c-specs", "R.a_b.c_d"),
    ("h", "c-specs", "h.dead"),
    ("h", "g", "h.G"),
    ("k", "c-proofs", "g.Net.shut"),
    ("g", "g", "app"),
    ("g", "c-face", "app.Net.seen"),
    ("g", "c-proofs", "app.Net.shut"),
    ("g", "c-specs", "app.Net.In.hid"),
    ("e", "l_x", "Q"),
    ("c-specs", "c-specs", "R.k.a.longer.way"),
    ("c-face", "c-face", "R.c"),
    ("e", "c-face", "also"),
    ("f", "c-specs", "x"),
    ("f", "c-proofs", "x.More"),
    ("c-specs", "c-specs", "R.c.specs"),
    ("c-proofs", "c-specs", "R.c.specs"),
    ("c-proofs", "c-proofs", "R.c.proofs"),
    ("c-face", "c-specs", "own.specs"),
    ("c-face", "c-proofs", "own.proofs"),
    ("d", "c-face", "R.c"),
    ("e", "c-face", "R.c"),
];

fn names(of: &str) -> String {
    format!("abbrev pub t : Type 1\nt = {of}\n")
}

/// The files, and what becomes of each: admitted, or refused with these words.
fn laid() -> Vec<(&'static str, String, Option<&'static str>)> {
    let over = |line: &str, of: &str| format!("{line}\n\n{}", names(of));
    let mods = |all: &str| (all.split(' ').map(|m| format!("pub mod {m}\n"))).collect::<String>();
    let near = "pub data N : Type 0 where\n  z : N\n\npub a : N\na = z\n\nabbrev pub Is : Type 0\nIs = Path N a z\n\nabbrev pub t : Type 1\nt = R.Syntax.t\n\ninfixl 20 ◌⊕◌\npub ◌⊕◌ : N → N → N\nx ⊕ y = x\n\npub far : N\nfar = z\n\nabbrev pub IsFar : Type 0\nIsFar = Path N far z\n";
    let shows = |from: &str| format!("from {from} use Is, z\n\npub p : Is\np = λ i. z\n");
    vec![
        (
            "R/Lib",
            format!(
                "pub mod Syntax\n\n{}",
                names("Type 0").replace("t :", "k :").replace("t =", "k =")
            ),
            None,
        ),
        ("R/Syntax", names("Type 0"), None),
        (
            "c-specs/Lib",
            mods("Near A B C D E F G H I J K L M N O P Q S Rec Two T U V W"),
            None,
        ),
        ("c-specs/Near", near.into(), None),
        ("c-specs/A", names("R.c.specs.Near.t"), None),
        (
            "c-specs/B",
            over("from R.c.specs.Near use t as u", "u"),
            None,
        ),
        ("c-specs/C", over("use R.c.specs.Near", "Near.t"), None),
        ("c-specs/D", over("use R.c.specs", "specs.Near.t"), None),
        (
            "c-specs/E",
            over("use R.c.specs as S\nfrom S.Near use t as u", "u"),
            None,
        ),
        (
            "c-specs/F",
            over("abbrev s : Type 1\ns = Type 0", "package.R.c.specs.F.s"),
            None,
        ),
        ("c-specs/G", names("R.c.proofs.Echo.t"), Some("R.c")),
        (
            "c-specs/H",
            "use R.c.proofs.Echo\n".into(),
            Some("not found: `R.c.proofs`"),
        ),
        ("c-specs/I", names("c-specs.Near.t"), Some("c-specs")),
        (
            "c-specs/J",
            "use c-specs.Near\n".into(),
            Some("mounted here, at `R.c.specs`"),
        ),
        (
            "c-specs/K",
            shows("R.c.specs.Near"),
            Some("from R.c.specs.Near use a"),
        ),
        (
            "c-specs/L",
            "from R.c.specs.Near use none\n".into(),
            Some("module `R.c.specs.Near` has no `none`"),
        ),
        ("c-specs/M", "use R.c\n".into(), Some("not found: `R.c`")),
        ("c-proofs/Lib", "pub mod Echo\nmod Hid\n".into(), None),
        ("c-specs/P", over("from R use k", "R.k"), None),
        (
            "c-specs/Q",
            over("from R.c.specs.Near use N", "Is"),
            Some("module `R.c.specs.Near`, which"),
        ),
        (
            "c-specs/S",
            "from R.c.specs.Near use N\nuse c-specs.Near\n".into(),
            Some("mounted here, at `R.c.specs`"),
        ),
        (
            "c-specs/Rec",
            format!(
                "pub record Rec : Type 1 where\n  pub t : Type 0\n\n{}",
                names("Type 0")
            ),
            None,
        ),
        (
            "c-specs/Two",
            "pub use R.c.specs.Rec\npub from R.c.specs.Rec use Rec\n".into(),
            None,
        ),
        (
            "c-specs/T",
            "pub from R.c.specs.Two.Rec use t\n".into(),
            None,
        ),
        (
            "c-specs/U",
            over("use R.c.specs.Two", "Path _ Two.Rec.t Two.Rec.t"),
            None,
        ),
        (
            "c-specs/W",
            "from R.c.specs.Near use N\n\nf : N → N\nf x = elim x as (λ _. N) [ ]\n".into(),
            Some("`R.c.specs.Near.z ↦"),
        ),
        (
            "c-specs/V",
            "from R.c.specs.Near use N, z\n\npub v : N\nv = z ⊕ z\n".into(),
            Some("which module `R.c.specs.Near` has"),
        ),
        (
            "d/G",
            shows("R.c.specs.Near").replace("Is", "IsFar"),
            Some("‹out of reach R.c.specs.Near.far›"),
        ),
        ("c-proofs/Hid", names("Type 0"), None),
        ("c-specs/N", "use R.c.specs.O\n".into(), Some("R.c.specs.O")),
        ("c-specs/O", "use R.c.specs.N\n".into(), Some("R.c.specs.N")),
        (
            "c-face/Enters",
            names("own.proofs.Hid.t"),
            Some("private to `own.proofs`"),
        ),
        (
            "c-proofs/Echo",
            over("pub mod In\nfrom R.c.specs.Near use N", "R.c.specs.A.t"),
            None,
        ),
        ("c-face/Lib", mods("specs proofs Enters"), None),
        ("c-face/specs", mods("Near"), None),
        (
            "c-face/specs/Near",
            "pub from own.specs.Near use N, z, a, Is, IsFar, t\n".into(),
            None,
        ),
        ("c-face/proofs", "pub use own.proofs.Echo\n".into(), None),
        ("d/Lib", mods("A B C D E F G"), None),
        (
            "d/A",
            over("from R.c.specs.Near use N", "R.c.specs.Near.t"),
            None,
        ),
        ("d/B", over("use R.Syntax", "R.c.proofs.Echo.t"), None),
        (
            "d/C",
            shows("R.c.specs.Near"),
            Some("from R.c.specs.Near use a"),
        ),
        ("d/D", "use c-specs.Near\n".into(), Some("c-specs")),
        ("e/Lib", mods("A B C D"), None),
        ("l_x/Lib", names("Type 0"), None),
        ("e/D", over("use Q", "l_x.t"), Some("l_x")),
        ("e/C", over("use also.specs.Near", "R.c.specs.Near.t"), None),
        (
            "d/E",
            over("use R as Q\nfrom Q.c.specs.Near use N", "Q.c.proofs.Echo.t"),
            None,
        ),
        ("g/Lib", mods("Net A B C D Both"), Some("it has two files")),
        (
            "g/Net/Lib",
            over(
                "pub mod seen\nmod shut\npub mod In\nuse app.Net.seen\nfrom shut.Echo use t as u",
                "shut.Echo.In.t",
            ),
            None,
        ),
        (
            "g/Net/In",
            over(
                "mod hid\nuse app.Net.shut.Echo\npub use app.Net.seen as S",
                "hid.Near.t",
            ),
            None,
        ),
        (
            "g/A",
            shows("app.Net.seen.specs.Near"),
            Some("from app.Net.seen.specs.Near use a"),
        ),
        (
            "g/B",
            names("app.Net.shut.Echo.t"),
            Some("private to `app.Net`"),
        ),
        (
            "g/C",
            "use c-face.specs\n".into(),
            Some("mounted here, at `app.Net.seen`"),
        ),
        (
            "g/D",
            over("use app.Net as N", "N.seen.proofs.Echo.t"),
            None,
        ),
        (
            "h/Lib",
            over(
                "pub mod A\npub mod B\npub mod G\nfrom G.Net.seen.specs.Near use N",
                "G.Net.In.S.proofs.Echo.t",
            ),
            None,
        ),
        (
            "h/A",
            shows("h.G.Net.seen.specs.Near"),
            Some("from h.G.Net.seen.specs.Near use a"),
        ),
        (
            "h/B",
            over("use h.G.Net.seen.specs", "c-face.specs.Near.t"),
            Some("c-face"),
        ),
        ("d/F", over("use R.c.proofs.Echo", "Echo.In.t"), None),
        ("c-proofs/Echo/In", names("Type 0"), None),
        (
            "k/Lib",
            over("from g.Net.shut.Echo use t as u", "g.Net.shut.Echo.In.t"),
            None,
        ),
        (
            "m/Lib",
            shows("h.G.Net.seen.specs.Near"),
            Some("from h.G.Net.seen.specs.Near use a"),
        ),
        ("n/Lib", mods("A B C"), None),
        (
            "n/A",
            shows("R.a_b.c_d.Near"),
            Some("from R.a_b.c_d.Near use a"),
        ),
        ("n/B", names("R.a_b.c_d.Near.t"), None),
        ("n/C", over("use R.a_b.c_d", "c_d.Near.t"), None),
        ("f/Lib", mods("B C"), None),
        ("f/B", names("x.More.Echo.t"), None),
        ("f/C", names("x.A.t"), None),
        ("e/A", names("R.c.specs.Near.t"), None),
        ("e/B", "use R.none.X\n".into(), Some("module `R.none`")),
    ]
}

fn held_to_what_is_wanted(c: &LibraryChecked) -> usize {
    let mut held = 0;
    for (file, _, wanted) in laid() {
        let at = |m: &&crate::session::ModuleReport| {
            (m.path.as_ref()).is_some_and(|p| p.ends_with(format!("{file}.antt")))
        };
        let Some(m) = c.modules.iter().find(at) else {
            continue;
        };
        let errors = (m.decls.iter().flat_map(|d| &d.errors)).chain(&m.stopped);
        let warned = (m.header_warnings.iter()).map(crate::report::header_warning_text);
        let said: String = (errors.map(|e| e.words().into_owned()).chain(warned)).collect();
        let covers = ["c-specs/Two", "c-specs/T", "c-specs/U"].contains(&file);
        assert_eq!(
            covers,
            said.contains("`package.R.c.specs.Rec.t`"),
            "{file}: {said}"
        );
        // (no text is shown a name that it cannot write, but for one that it wrote, and in advice on the project file)
        let wrote = |name: &&str| m.src.contains(name) || said.contains("antt-project.json");
        let names = ["c-specs", "c-proofs", "c-face"];
        assert!(
            names.iter().all(|n| wrote(n) || !said.contains(n)),
            "{file}: {said}"
        );
        match wanted {
            None => assert!(m.accepted(), "{file}: {said}"),
            Some(words) => assert!(!m.accepted() && said.contains(words), "{file}: {said}"),
        }
        held += 1;
    }
    held
}

/// A library gains a child where another is mounted: the check is refused, whatever it has kept. So is one with a mount in the library's own tree where a file lies.
#[test]
fn nothing_stands_once_a_mount_meets_a_child() {
    let dir = std::env::temp_dir().join(format!("antt-mounts-meet-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let write = |file: &str, text: &str| {
        let at = dir.join(file);
        std::fs::create_dir_all(at.parent().expect("a folder")).expect("made");
        std::fs::write(at, text).expect("written");
    };
    write("X/Lib.antt", &names("x.M.t"));
    write("K/Lib.antt", &names("Type 0"));
    write("L/M.antt", "");
    let mut project = project_of(&dir, &[("X", &[1, 2]), ("K", &[]), ("L", &[])]);
    project.mounts = Vec::from([(2, "x"), (1, "x.M")].map(|(library, at)| Mount {
        by: 0,
        library,
        at: at.to_string(),
    }));
    for (l, own, file, accepted) in [
        ("", "", false, true),
        ("", "", false, true),
        ("pub mod M\n", "", false, false),
        ("", "", false, true),
        ("", "-- no line\n", false, true),
        ("", "mod Own\n", false, true),
        ("", "mod Own\n", false, true),
        ("", "mod Own\n", true, false),
    ] {
        write("L/Lib.antt", l);
        write("X/Lib.antt", &format!("{own}\n{}", names("x.M.t")));
        if !own.is_empty() && project.mounts.len() == 2 {
            let at = "X.Own".to_string();
            project.mounts.push(Mount {
                by: 0,
                library: 1,
                at,
            });
        }
        if file {
            write("X/Own/Lib.antt", "");
        }
        let (project, dir) = (project.clone(), dir.join("cache"));
        let checked = antt_terms::with_large_stack(move |stack| {
            let opts = CheckOptions {
                cache: Some(Cache { dir, threads: 0 }),
                session_wanted: false,
                ..CheckOptions::on(stack)
            };
            check_library(&project, 0, opts).expect("listed").accepted()
        });
        assert_eq!(checked, accepted, "{l}");
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// A module above a mount has a `pub` name where the mount's path goes on. Beside a type or what a line brings, the check is refused even with a filled cache.
/// Beside a definition the direct path reads the mount, and a path through a row is refused once the mount exists.
#[test]
fn a_name_that_a_mount_meets_has_one_meaning() {
    let dir = std::env::temp_dir().join(format!("antt-mounts-name-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let write = |file: &str, text: &str| {
        let at = dir.join(file);
        std::fs::create_dir_all(at.parent().expect("a folder")).expect("made");
        std::fs::write(at, text).expect("written");
    };
    let accepted = |mounts: &[(usize, &str)]| {
        let mut project = project_of(&dir, &[("X", &[1, 2]), ("K", &[]), ("L", &[])]);
        let (by, dir) = (0, dir.join("cache"));
        project.mounts = (mounts
            .iter()
            .map(|&(library, at)| (library, at.to_string())))
        .map(|(library, at)| Mount { by, library, at })
        .collect();
        antt_terms::with_large_stack(move |stack| {
            let opts = CheckOptions {
                cache: Some(Cache { dir, threads: 0 }),
                session_wanted: false,
                ..CheckOptions::on(stack)
            };
            check_library(&project, 0, opts).expect("listed").accepted()
        })
    };
    let d = "pub d : record { t : Type 0 ; e : record { t : Type 0 } }\n\
             d = record { t = Unit {0} ; e = record { t = Unit {0} } }\n";
    write("K/Lib.antt", &names("Type 0"));
    write("L/Lib.antt", "pub mod M\npub mod N\n");
    write("L/N.antt", d);
    write("L/M/kid.antt", "pub mod low\npub from low use *\n");
    write("L/M/kid/low.antt", d);
    write("L/M/d.antt", "");
    write("X/Q.antt", "pub use x.M as MM\n");
    for way in ["d", "d.e"] {
        let at = format!("x.M.{way}");
        write(
            "X/Lib.antt",
            &format!("mod Q\n\n{}", names(&format!("{at}.t"))),
        );
        for (m, wanted) in [
            ("", true),
            ("pub record d : Type 1 where\n  pub t : Type 0\n", false),
            ("record d : Type 1 where\n  pub t : Type 0\n", true),
            ("mod _ where\n  pub data «d» : Type 0 where\n", false),
            (d, true),
            ("pub from L.N use d\n", false),
            ("pub use L.N as d\n", false),
            ("use L.N as d\n", true),
            ("pub mod kid\npub from kid use *\n", false),
            ("pub mod kid\nfrom kid use *\n", true),
            (&format!("pub mod d\n{d}"), way == "d.e"),
        ] {
            write("L/M.antt", m);
            assert_eq!(accepted(&[(2, "x"), (1, &at)]), wanted, "{at}: {m}");
        }
        write("L/M.antt", d);
        for (line, mm) in [
            ("", "Q.MM"),
            ("use Q.MM\n", "MM"),
            ("from Q use *\n", "MM"),
            ("use y.M as MM\n", "MM"),
        ] {
            for (field, beside_the_mount) in [
                (format!("{mm}.{way}.t"), false),
                (format!("({mm}.d).{}t", &"e."[..way.len() - 1]), true),
            ] {
                write(
                    "X/Lib.antt",
                    &format!("mod Q\n{line}\nt : Type 0\nt = {field}\n"),
                );
                assert!(accepted(&[(2, "x"), (2, "y")]), "{field}");
                let said = accepted(&[(2, "x"), (2, "y"), (1, &at)]);
                assert_eq!(said, beside_the_mount, "{at}: {line}{field}");
            }
        }
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// A reader in another library does not stand once the line of a mounted child has gone private.
#[test]
fn nothing_stands_once_a_mounted_child_is_private() {
    let dir = std::env::temp_dir().join(format!("antt-mounts-private-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let write = |file: &str, text: &str| {
        let at = dir.join(file);
        std::fs::create_dir_all(at.parent().expect("a folder")).expect("made");
        std::fs::write(at, text).expect("written");
    };
    write("r/Lib.antt", &names("g.seen.t"));
    write("c/Lib.antt", &names("Type 0"));
    let mut project = project_of(&dir, &[("r", &[1]), ("g", &[2]), ("c", &[])]);
    let (by, library, at) = (1, 2, "g.seen".to_string());
    project.mounts.push(Mount { by, library, at });
    for line in ["pub mod", "pub mod", "mod", "pub mod"] {
        write("g/Lib.antt", &format!("{line} seen\n"));
        let (project, dir) = (project.clone(), dir.join("cache"));
        let checked = antt_terms::with_large_stack(move |stack| {
            let opts = CheckOptions {
                cache: Some(Cache { dir, threads: 0 }),
                session_wanted: false,
                ..CheckOptions::on(stack)
            };
            check_library(&project, 0, opts).expect("listed").accepted()
        });
        assert_eq!(checked, line == "pub mod");
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// A host's resolver may say otherwise what a name means, and its project may have two libraries of one name.
#[test]
fn a_cache_wants_names_that_are_fixed() {
    use crate::session::{ModuleText, Modules, NoModules, ProjectModules, check_modules};
    struct Own;
    impl Modules for Own {
        fn read(&mut self, name: &str) -> Result<ModuleText, String> {
            NoModules.read(name)
        }
    }
    let dir = std::env::temp_dir().join(format!("antt-mounts-fixed-{}", std::process::id()));
    let mut project = project_of(&dir, &[("m", &[2]), ("p", &[]), ("q", &[])]);
    let apart = ProjectModules::new(project.clone(), 0);
    project.libraries[2].name = "p".into();
    let alike = ProjectModules::new(project, 0);
    antt_terms::with_large_stack(move |stack| {
        let opens = |resolve: &mut dyn Modules, cached: bool| {
            let (dir, threads) = (dir.join("cache"), 0);
            let cache = cached.then_some(Cache { dir, threads });
            let opts = CheckOptions {
                cache,
                ..CheckOptions::on(stack)
            };
            check_modules(&[], resolve, opts).is_ok()
        };
        let all: [Box<dyn Modules>; 3] = [Box::new(Own), Box::new(alike), Box::new(apart)];
        let said = all.map(|mut it| [false, true].map(|cached| opens(&mut *it, cached)));
        assert_eq!(said, [[true, false], [true, false], [true, true]]);
        let _ = std::fs::remove_dir_all(&dir);
    });
}

/// The same beneath another private line, which the reader may pass, however far down the two stand.
#[test]
fn nothing_stands_once_a_mounted_child_far_down_is_private() {
    for depth in [1, 63, 64] {
        let dir = std::env::temp_dir().join(format!("antt-mounts-deep-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let write = |file: String, text: &str| {
            let at = dir.join(file);
            std::fs::create_dir_all(at.parent().expect("a folder")).expect("made");
            std::fs::write(at, text).expect("written");
        };
        (0..depth).for_each(|k| write(format!("g/{}Lib.antt", "a/".repeat(k)), "pub mod a\n"));
        let (folder, at) = (
            "a/".repeat(depth),
            format!("g{}.b.seen", ".a".repeat(depth)),
        );
        write(format!("g/{folder}Lib.antt"), "mod b\npub mod r\n");
        write(format!("g/{folder}r.antt"), &names(&format!("{at}.t")));
        write("c/Lib.antt".into(), &names("Type 0"));
        let mut project = project_of(&dir, &[("g", &[1]), ("c", &[])]);
        let (by, library) = (0, 1);
        project.mounts.push(Mount { by, library, at });
        for line in ["pub mod", "pub mod", "mod", "pub mod"] {
            write(format!("g/{folder}b.antt"), &format!("{line} seen\n"));
            let (project, dir) = (project.clone(), dir.join("cache"));
            let checked = antt_terms::with_large_stack(move |stack| {
                let opts = CheckOptions {
                    cache: Some(Cache { dir, threads: 0 }),
                    session_wanted: false,
                    ..CheckOptions::on(stack)
                };
                check_library(&project, 0, opts).expect("listed").accepted()
            });
            assert_eq!(checked, line == "pub mod", "{depth}");
        }
        let _ = std::fs::remove_dir_all(&dir);
    }
}

/// Behind a mount `seen.p.x` is a field of `p` while the library has no child `p`. A reader does not stand when one comes, private or not, and is admitted when it goes.
#[test]
fn a_child_that_comes_beside_a_mounted_value_is_seen() {
    let dir = std::env::temp_dir().join(format!("antt-mounts-value-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let write = |file: &str, text: &str| {
        let at = dir.join(file);
        std::fs::create_dir_all(at.parent().expect("a folder")).expect("made");
        std::fs::write(at, text).expect("written");
    };
    write(
        "r/Lib.antt",
        "pub t : Type 0\nt = far.seen.p.x\n\npub u : Type 0\nu = (far.seen.p).x\n",
    );
    let mut project = project_of(&dir, &[("r", &[1]), ("c", &[])]);
    let (by, library, at) = (0, 1, "far.seen".to_string());
    project.mounts.push(Mount { by, library, at });
    let value =
        "pub record P : Type 1 where\n  pub x : Type 0\n\npub p : P\np = record { x = Unit {0} }\n";
    for line in ["", "mod p\n", "", "pub mod p\n", "mod p\n", ""] {
        write("c/Lib.antt", &format!("{line}\n{value}"));
        match line.is_empty() {
            true => drop(std::fs::remove_file(dir.join("c/p.antt"))),
            false => write("c/p.antt", "abbrev pub x : Type 1\nx = Type 0\n"),
        }
        let (project, dir) = (project.clone(), dir.join("cache"));
        let checked = antt_terms::with_large_stack(move |stack| {
            let opts = CheckOptions {
                cache: Some(Cache { dir, threads: 0 }),
                session_wanted: false,
                ..CheckOptions::on(stack)
            };
            check_library(&project, 0, opts).expect("listed").accepted()
        });
        assert_eq!(checked, line.is_empty(), "{line}");
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// A library gains, loses or changes a place while other mounts lie on the way to its modules. A check over the cache says what a fresh check says.
#[test]
fn nothing_stands_once_the_places_of_a_library_move() {
    let dir = std::env::temp_dir().join(format!("antt-mounts-places-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let write = |file: &str, text: &str| {
        let at = dir.join(file);
        std::fs::create_dir_all(at.parent().expect("a folder")).expect("made");
        std::fs::write(at, text).expect("written");
    };
    let data = "pub data N : Type 0 where\n  z : N\n\n";
    let d = "pub d : record { t : Type 0 }\nd = record { t = Unit {0} }\n";
    write(
        "K/Lib.antt",
        &format!("{data}abbrev pub t : Type 0\nt = N\n"),
    );
    write("J/Lib.antt", "abbrev pub t : Type 0\nt = Unit {0}\n");
    write("L/Lib.antt", "pub mod M\n");
    write("L/M.antt", &format!("{data}{d}"));
    let passes = "from L.M use N\npub use L.M as MM\n\npub f : N → Unit {0}\nf x = tt\n";
    write("R/Lib.antt", passes);
    let field = "t : Type 0\nt = R.MM.d.t\n";
    let below = "use y.M as A\nuse y.M.d as K1\nuse x.M.d as J1\n\nw : A.d.t\nw = K1.z\n\nk : Type 0\nk = J1.t\n";
    let goal = "from R use f\n\ng : Unit {0}\ng = f ?\n";
    for (n, (text, mounts)) in [
        (field, ["L@w J@y.M.d", "L@w J@y.M.d L@y"]),
        (field, ["K@L J@y.M.d", "K@L J@y.M.d L@y"]),
        (field, ["L@X.w J@y.M.d", "L@y J@y.M.d"]),
        (below, ["L@y K@y.M.d J@x.M.d", "L@y K@y.M.d J@x.M.d L@x"]),
        (goal, ["K@L J@y.o", "K@L J@y.o L@y"]),
    ]
    .into_iter()
    .enumerate()
    {
        write("X/Lib.antt", text);
        let said = |mounts: &str| {
