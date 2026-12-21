// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Interfaces ([`crate::interface`]): a text fares over them as over the sources, their bytes go by what is shown alone, and what they give up.

use crate::interface::Taken;
use crate::project::{PROJECT_FILE, Project};
use crate::session::{
    Cache, CheckOptions, ModuleReport, Own, Status, check_library, check_project,
    check_project_below,
};
use std::path::PathBuf;

/// The library `r`.
const TREE: [(&str, &str); 7] = [
    ("Lib", "pub mod a\npub mod b\n"),
    ("a", "pub mod T\npub mod d\npub mod Face\npub mod In\n"),
    (
        "a/T",
        "pub wide : Type 0\nwide = Unit {0}\n\nown : Type 0\nown = Unit {0}\n\npub shut : Type 0\nshut = Unit {0}\n\nabbrev pub short : Type 0\nshort = Unit {0}\n\npub record R : Type 0 where\n  pub x : Unit {0}\n  k : shut\n\npub lemma : Path (Unit {0}) tt tt\nlemma = λ i. tt\n",
    ),
    ("a/d", ""),
    (
        "a/Face",
        "pub use r.a.T as Shown\npub from r.a.T use shut\n",
    ),
    ("a/In", ""),
    ("b", ""),
];

/// The libraries `r` and `out`, which mounts it. They go when this is dropped.
struct Laid(PathBuf);

impl Laid {
    fn new(test: &str) -> Laid {
        let dir = std::env::temp_dir().join(format!("antt-iface-{test}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let laid = Laid(dir);
        laid.write("r/antt-project.json", r#"{"name": "r"}"#);
        let out = r#"{"name": "out", "mounts": {"r": "../r"}}"#;
        laid.write("out/antt-project.json", out);
        laid.text("out/Lib", "");
        for (module, text) in TREE {
            laid.text(&format!("r/{module}"), text);
        }
        laid
    }

    fn write(&self, file: &str, text: &str) {
        let at = self.0.join(file);
        std::fs::create_dir_all(at.parent().expect("a folder")).expect("made");
        std::fs::write(at, text).expect("written");
    }

    /// `module`: the library, a slash, and the file's path below its `src`.
    fn text(&self, module: &str, text: &str) {
        let (library, file) = module.split_once('/').expect("a library and a file");
        self.write(&format!("{library}/src/{file}.antt"), text);
    }

    /// Of a check of `library`: the first refusal with its advice, or nothing; and the modules that were not taken from their files.
    fn checked(&self, library: &str, cached: bool) -> (String, Vec<String>) {
        let file = self.0.join(library).join(PROJECT_FILE);
        let (project, dir) = (Project::read(&file).expect("read"), self.0.join("cache"));
        antt_terms::with_large_stack(move |stack| {
            let opts = CheckOptions {
                cache: cached.then_some(Cache { dir, threads: 0 }),
                interfaces: Taken::Unlinked,
                session_wanted: false,
                ..CheckOptions::on(stack)
            };
            let modules = check_library(&project, 0, opts).expect("listed").modules;
            let refused = |m: &ModuleReport| {
                let of_a_declaration = (m.decls.iter().filter(|d| d.status != Status::Admitted))
                    .find_map(|d| d.errors.first());
                let first = m.stopped.as_ref().or(of_a_declaration)?;
                Some(first.words().into_owned())
            };
            let anew = |m: &&ModuleReport| m.origin.taken_from_its_file().is_none();
            let mut anew: Vec<_> = (modules.iter().filter(anew).map(|m| m.name.clone())).collect();
            anew.sort();
            (modules.iter().find_map(refused).unwrap_or_default(), anew)
        })
    }
}

impl Drop for Laid {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// What `r.a.T` has besides: an instance, an operator that unfolds, a pattern, a body that another opens. `r.a` passes on a definition of a private module with no right to unfold it.
const MORE: &str = "\npub record C (A : Type 0) : Type 1 where\n  pub c : Type 0\n\npub f : (A : Type 0) ⦃x : C A⦄ → Type 0\nf A = A\n\ninstance pub i : C (Unit {0})\ni = record { c = Unit {0} }\n\ninfixr 5 ◌⊗◌\nabbrev pub ◌⊗◌ : Type 0 → Type 0 → Type 0\nA ⊗ B = A × B\n\npub data N : Type 0 where\n  z : N\n  s : N → N\n\npattern abbrev pub one : N\none = s z\n\ntwo : N\ntwo = s one\n\nunfoldable pub opens : N\nunfolding two\nopens = two\n\npub stays : N\nstays = two\n";

/// Each with whether it is accepted.
const OVER_MORE: [(&str, bool); 9] = [
    (
        "from r.a.T use f, i\n\ny : Type 0\ny = f (Unit {0})\n",
        true,
    ),
    (
        "from r.a.T use ◌⊗◌\n\ny : Unit {0} ⊗ Unit {0} ⊗ Unit {0}\ny = (tt, (tt, tt))\n",
        true,
    ),
    (
        "from r.a.T use N, z, one\n\ny : N → N\ny one = z\ny n = n\n",
        true,
    ),
    (
        "from r.a.T use N, z, s, opens\n\ny : Path N opens (s (s z))\nunfolding opens\ny = λ i. s (s z)\n",
        true,
    ),
    (
        "from r.a.T use N, z, s, stays\n\ny : Path N stays (s (s z))\nunfolding stays\ny = λ i. s (s z)\n",
        false,
    ),
    ("y : r.a.T.R → Unit {0}\ny v = v.x\n", true),
    ("y : r.a.T.R → r.a.T.shut\ny v = v.k\n", false),
    ("y : r.a.here\nunfolding r.a.here\ny = tt\n", false),
    ("y : Type 0\ny = r.a.P.here\n", false),
];

impl Laid {
    fn with_more(test: &str) -> Laid {
        let laid = Laid::new(test);
        laid.text("r/a/T", &format!("{}{MORE}", TREE[2].1));
        laid.text("r/a", &format!("{}mod P\npub from P use here\n", TREE[1].1));
        laid.text("r/a/P", "pub here : Type 0\nhere = Unit {0}\n");
        laid
    }

    /// What `antt interface` writes of the module `root` of `r`, under `opts` as `how` changes them.
    fn interface_by(&self, root: &str, how: fn(&mut CheckOptions)) -> Vec<u8> {
        let project = Project::read(&self.0.join("r").join(PROJECT_FILE)).expect("read");
        let folder = self.0.join("r/src").canonicalize().expect("there");
        let folder = root.split('.').skip(1).fold(folder, |at, it| at.join(it));
        let (root, dir) = (root.to_string(), self.0.join("cache"));
        let carry = Some(Own {
            shows: [root.clone()].into(),
            interface: true,
            hands_back: true,
            ..Default::default()
        });
        antt_terms::with_large_stack(move |stack| {
            let mut opts = CheckOptions {
                cache: Some(Cache { dir, threads: 0 }),
                interfaces: Taken::Unlinked,
                session_wanted: false,
                carry,
                ..CheckOptions::on(stack)
            };
            how(&mut opts);
            let checked = check_project_below(&project, &[0], Some(&folder), opts);
            let session = checked.expect("opened").session;
            assert!(session.modules.iter().all(|m| m.all_admitted()));
            assert!(matches!(session.carried, Some(Ok(_))));
            crate::interface::written(&root, &session.handed_back.parts)
        })
    }

    fn interface(&self, root: &str) -> Vec<u8> {
        self.interface_by(root, |_| {})
    }

    /// The modules `r.<path>` with all below them give way to their interfaces.
    fn gives_way(&self, paths: &[&str]) {
        let of = |path: &&str| self.interface(&format!("r.{}", path.replace('/', ".")));
        for (path, bytes) in paths.iter().zip(Vec::from_iter(paths.iter().map(of))) {
            let at = self.0.join("r/src").join(path);
            _ = std::fs::remove_dir_all(&at);
            std::fs::remove_file(at.with_extension("antt")).expect("a file");
            std::fs::write(at.with_extension("iantt"), bytes).expect("written");
        }
    }

    /// `out` mounts these bytes as `r`.
    fn mounts(&self, bytes: &[u8]) {
        std::fs::write(self.0.join("r.iantt"), bytes).expect("written");
        let out = r#"{"name": "out", "mounts": {"r": "../r.iantt"}}"#;
        self.write("out/antt-project.json", out);
    }

    /// As [`Laid::is`], but over a cache alone: twice.
    #[track_caller]
    fn fares(&self, module: &str, text: &str, accepted: bool, with: &str) {
        self.text(module, text);
        for _ in 0..2 {
            let (why, _) = self.checked(module.split('/').next().expect("a library"), true);
            assert!(
                why.is_empty() == accepted && why.contains(with),
                "{module}: {text}\n{why}"
            );
        }
        self.text(module, "");
    }
}

/// From `r.b` over one file for `r.a`, and from `out` over one that it mounts.
#[test]
fn a_text_fares_over_a_view_from_outside_as_over_the_sources() {
    let laid = Laid::with_more("outside");
    for (text, it) in OVER_MORE {
        laid.fares("r/b", text, it, "");
        laid.fares("out/Lib", text, it, "");
    }
    let all = laid.interface("r");
    laid.gives_way(&["a"]);
    assert!(laid.interface("r") == all, "over an interface");
    laid.mounts(&all);
    for (text, it) in OVER_MORE {
        laid.fares("r/b", text, it, "");
        laid.fares("out/Lib", text, it, "");
    }
    // (a module that has a file goes by it)
    laid.write("r/src/a.iantt", "not read");
    laid.text("r/a", "pub n : Type 0\nn = Unit {0}\n");
    laid.fares("r/b", "y : Type 0\ny = r.a.n\n", true, "");
}

/// So do named blocks: nested, hidden, passed on, and over two interfaces.
#[test]
fn a_text_fares_over_blocks_as_over_the_sources() {
    let laid = Laid::new("blocks");
    let blocks = "pub mod X where\n  abbrev pub f : Type 0\n  f = Unit {0}\n\n  kept : Type 0\n  kept = f\n\n  \
        pub mod Y where\n    unfoldable pub g : Type 0\n    g = f\n\nmod Shut where\n  abbrev pub q : Type 0\n  q = X.f\n\n\
        pub from Shut use q as qq\n";
    laid.text("r/a/In", blocks);
    laid.text("r/a/d", "pub use r.a.In.X as Z\n");
    let over = [
        ("y : r.a.In.X.f\ny = tt\n", true),
        ("from r.a.d.Z.Y use g\n\ny : g\nunfolding g\ny = tt\n", true),
        ("use r.a.d.Z.Y\n\ny : Y.g\ny = tt\n", false),
        ("y : r.a.In.qq\ny = tt\n", true),
        ("y : Type 0\ny = r.a.In.X.kept\n", false),
        ("y : Type 0\ny = r.a.In.Shut.q\n", false),
        ("y : Type 0\ny = r.a.In.f\n", false),
    ];
    let all = laid.interface("r");
    for round in 0..3 {
        (over.iter()).for_each(|(text, it)| laid.fares("out/Lib", text, *it, ""));
        match round {
            0 => laid.gives_way(&["a/In"]),
            _ => laid.mounts(&all),
        }
        assert!(laid.interface("r") == all, "over an interface");
    }
}

/// Not by the cache, the threads, the folder or the order of the lines.
#[test]
fn the_bytes_go_by_the_sources() {
    let laid = Laid::with_more("same");
    let lines = [
        "pub use r.a.T as X",
        "pub use r.a.d as Y",
        "pub from r.a.T use N, z",
    ];
    // (enough for threads to share)
    let many = (0..300).map(|k| format!("pub x{k} : Type 0\nx{k} = Unit {{0}}\n\n"));
    let more = String::from_iter(many);
    laid.text("r/a/In", &more);
    laid.text("r/b", &(lines.join("\n") + "\n"));
    let cold = laid.interface("r");
    assert!(laid.interface("r") == cold, "warm");
    laid.interface_by("r", |opts| {
        opts.limits = opts.limits.with_max_steps(1 << 40);
    });
    assert!(laid.interface("r") == cold, "after other limits");
    let moved = Laid::with_more("same-elsewhere");
    moved.text("r/a/In", &more);
    let lines = Vec::from_iter(lines.into_iter().rev());
    moved.text("r/b", &format!("-- turned\n{}\n", lines.join("\n")));
    let on_threads = moved.interface_by("r", |opts| {
        let places = crate::session::Threads::new(4, || None);
        opts.places = Some(std::sync::Arc::new(places));
    });
    assert!(on_threads == cold, "elsewhere");
}

/// All of the part has entered before the first walk on a thread, which then asks for a name that the part lacks.
#[test]
fn a_part_that_was_opened_before_the_walks_counts_as_open() {
    let laid = Laid::new("opened-first");
    let low = "pub data N : Type 0 where\n  z : N\n  s : N → N\n\nabbrev pub E : N → N → Type 0\nE a b = Path N a b\n\npub data V : Type 0 where\n";
    laid.text("out/Lib", "pub mod A\npub mod C\n");
    laid.text(
        "out/C",
        "use out.A.B as Q\nfrom out.A use f\n\ng : r.b.none\ng = r.b.z\n",
    );
    let a = "pub mod B\nfrom r.b use N, s, z\n\nrecord Bad : Type 0 where\n  x : Nope\n\nunfoldable pub f : N → N\nf z = z\nf (s n) = s (f n)\n";
    laid.text("out/A", a);
    let b = "from out.A use f\nfrom r.b use N, V, E, s, z\n\nabbrev W : Type 0\nW = V\n\nh : (n : N) → E (f n) z → E (f (s n)) (s z)\nunfolding f\nh n e = rw e\n";
    laid.text("out/A/B", b);
    for (more, allow_holes) in [("  v : V\n", true), ("", false)] {
        laid.text("r/b", &format!("{low}{more}"));
        laid.mounts(&laid.interface("r"));
        let project = Project::read(&laid.0.join("out").join(PROJECT_FILE)).expect("read");
        let dir = laid.0.join("cache");
        let again = antt_terms::with_large_stack(move |stack| {
            let places = crate::session::Threads::new(4, || None);
            let opts = CheckOptions {
                cache: Some(Cache { dir, threads: 0 }),
                interfaces: Taken::Unlinked,
                session_wanted: false,
                allow_holes,
                places: Some(std::sync::Arc::new(places)),
                ..CheckOptions::on(stack)
            };
            let checked = check_library(&project, 0, opts).expect("listed");
            checked.first_attempt.map(|it| it.why)
        });
        assert_eq!(again, None);
    }
}

/// What opens with a name of another library is handed on, for a reader that has that library; also through a file that passes it on.
#[test]
fn what_opens_with_a_name_of_another_library_is_handed_on() {
    let laid = Laid::new("opens-with");
    laid.write("q/antt-project.json", r#"{"name": "q"}"#);
    let r = r#"{"name": "r", "mounts": {"q": "../q"}}"#;
    laid.write("r/antt-project.json", r);
    let low = "pub data N : Type 0 where\n  z : N\n\nunfoldable pub f : N\nf = z\n";
    let head = "unfoldable from q use f\nfrom q use N, z\n\n";
    let mid = "abbrev pub g : N\nunfolding f\ng = f\n\npub record R : Type 0 where\n  pub e : unfold f in Path N f z\n";
    let top = "a : Path N r.a.d.g z\nunfolding f\na = λ _. z\n\nb : r.a.d.R\nunfolding f\nb = record { e = λ _. z }\n";
    laid.text("q/Lib", low);
    laid.text("r/a/d", &format!("{head}{mid}"));
    laid.gives_way(&["a/d"]);
    laid.fares("r/b", &format!("{head}{top}"), true, "");
    laid.text("r/a/Face", "pub from r.a.d use g, R\n");
    laid.gives_way(&["a/Face"]);
    std::fs::remove_file(laid.0.join("r/src/a/d.iantt")).expect("a file");
    let top = top.replace("r.a.d", "r.a.Face");
    laid.fares("r/b", &format!("{head}{top}"), true, "");
}

/// So too with a name of a module beside it.
#[test]
fn what_opens_with_a_name_of_its_own_library_is_handed_on() {
    let laid = Laid::new("opens-beside");
    laid.text("r/a/In", "unfoldable pub M : Type 0\nM = Unit {0}\n");
    let n = "from r.a.In use M\n\nabbrev pub N : Type 0\nunfolding M\nN = Unit {0} → M\n";
    laid.text("r/a/d", n);
    laid.gives_way(&["a/d"]);
    let top = "from r.a.In use M\n\nt : r.a.d.N → Unit {0} → M\nunfolding M\nt f = f\n";
    laid.fares("r/b", top, true, "");
}

/// What rests on a module that met the byte budget says so, and no longer once that module does not meet it.
#[test]
fn the_mark_of_a_budget_goes_with_its_cause() {
    let laid = Laid::new("budget");
    let low = "pub v : Unit {0}\nv = tt\n";
    let says = |file: &[u8]| file.windows(6).any(|it| it == b" alone");
    let felt = format!("{low}\nfeels_the_bytes : Unit {{0}}\nfeels_the_bytes = tt\n");
    laid.text("r/b", "pub w : Unit {0}\nw = r.a.In.v\n");
    for (text, marked) in [(&*felt, true), (&felt, true), (low, false)] {
        laid.text("r/a/In", text);
        let file = laid.interface_by("r.b", |it| it.limits = it.limits.with_max_bytes(2 << 30));
