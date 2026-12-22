




























                    compare_files(&before, &modules_files(files_of(cache))),
                    what,
                "over a cache filled without it",
                "with the extension again",
                "without the extension, on threads",
                "{nat}from base.Sums use five\n\nabbrev pub ten : Id ℕᴺ (five +ᴺ five) 10\nten = refl\n\nabbrev pub big : Id ℕᴺ (100000 *ᴺ 100000) 10000000000\nbig = refl\n"
                "{}: of the five libraries' modules two.Peek alone is to be refused, and these are: {refused:?}",
                ("without the extension, on threads, the cache", &on_threads),
                ("without the extension, the cache", &cache),
                (part.modules.iter().map(|&at| modules[at].name.clone())).collect();
                );
                ..how
                .or_else(|| compare_files(&files, &files_of(&cache)))
                .to_string(),
                all
                all.retain(|name, _| !name.starts_with("records/"));
                differs_from_fresh(&fresh, &copied),
                differs_from_fresh(&with, &again),
                differs_from_fresh(&with, &over),
                failures.push(format!("{}, {leg}, {way}: {d}", root.display()));
                false => drop(std::fs::copy(&p, &to).expect("copied")),
                false => text.replace(to, from),
                five.display()
                held(
                natives: NativeSet::none_of(natives.registry()),
                None => (tree, none),
                Some(tree) => (tree, nat),
                true => copy(&p, &to),
                true => text.replace(from, to),
            "abbrev pub p : Type 1\np = Type 0\n".to_string(),
            "antt-project.json",
            "antt-project.json",
            "base/A.antt",
            "base/antt-project.json",
            "base/B.antt",
            "base/Bee.antt",
            "base/Bool.antt",
            "base/N.antt",
            "base/Pad.antt",
            "base/Pins.antt",
            "base/Plain.antt",
            "base/Sums.antt",
            "from base.A use a\nfrom one.Util use u\n\nabbrev pub m : Type 1\nm = a\n",
            "from base.A use a\nfrom two.Util use v\n\nabbrev pub m : Type 2\nm = v\n",
            "from base.B use b\n\nabbrev pub a : Type 1\na = b\n",
            "from base.Bool use Bool, not\nfrom one.Util use u\nfrom two.Main use m\n\nabbrev pub t : Bool\nt = not u\n\nabbrev pub tm : Type 2\ntm = m\n",
            "from base.Bool use Bool, true, not\n\nabbrev pub u : Bool\nu = not (not true)\n",
            "from base.Bool use Bool\nfrom one.Util use u\n\nabbrev pub p : Bool\np = u\n",
            "from base.C use c\n\nabbrev pub b : Type 1\nb = c\n",
            "from base.N use ℕ, zero\n\nabbrev pub pad : ℕ\npad = zero\n",
            "from base.N use ℕ, zero\nfrom one.Ay use a\nfrom base.Bee use b\n\nabbrev pick : {m : ℕ} → Id ℕ (a m) (b zero) → ℕ\npick p = zero\n\nabbrev pub uses : ℕ\nuses = pick refl\n",
            "from base.N use ℕ\n\nabbrev pub a : ℕ → ℕ\na n = n\n",
            "from base.N use ℕ\nfrom base.Pad use pad\n\nabbrev pub b : ℕ → ℕ\nb n = n\n",
            "mid/antt-project.json",
            "mid/Beside.antt",
            "mid/Over.antt",
            "ONE-SESSION-ORACLE: {} difference(s) from what a check of each library by itself says or leaves in the cache (the reference). What antt says of a project must not depend on its libraries being checked in one session:\n{}",
            "one/antt-project.json",
            "one/Ay.antt",
            "one/Main.antt",
            "one/Uses.antt",
            "one/Util.antt",
            "pub data Bool : Type 0 where\n  true false : Bool\n\nabbrev pub not : Bool → Bool\nnot true = false\nnot false = true\n",
            "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n",
            "stopped {:?}\n{}",
            "stopped {:?}\n{}",
            "top/All.antt",
            "top/antt-project.json",
            "top/T.antt",
            "top/Wrong.antt",
            "two/antt-project.json",
            "two/Main.antt",
            "two/Peek.antt",
            "use base.Sums\nfrom base.Plain use p\n\nabbrev pub q : Type 1\nq = p\n".to_string(),
            "use mid.Over\nfrom mid.Beside use q\n\nabbrev pub r : Type 1\nr = q\n".to_string(),
            (antt_root().join("lib"), none),
            (errors.clone(), none),
            (five.clone(), none),
            (name, part.unusable, names)
            ));
            ),
            );
            );
            );
            ..how.options(Some(&cache))
            ..options(self.stack, cache.map(|dir| (dir, 1)), self.holes)
            .collect(),
            .collect(),
            .expect("a session");
            .iter()
            .iter()
            .map(|m| (m.name.clone(), said_of(m)))
            .map(|m| (m.name.clone(), verdicts_of(m)))
            // (as `antt check DIR` asks)
            // with it again, over that same cache; and over a cache that a run without it filled
            ] {
            _ => {}
            common::write(p, format!("{text}{more}")).expect("written");
            common::write(root.join(file), text).expect("written");
            continue;
            decls.collect::<Vec<_>>().join("\n")
            decls.collect::<Vec<_>>().join("\n")
            failures.extend(difference.map(|d| format!("{}, {leg}, {what}: {d}", root.display())));
            failures.extend(f);
            failures.extend(f);
            failures.join("\n")
            failures.len(),
            failures.push(format!(
            for (what, cache) in [
            format!(
            format!("{nat}\nabbrev pub five : ℕᴺ\nfive = 2 +ᴺ 3\n"),
            format!("{nat}from base.Sums use five\n\nabbrev pub sum : Id ℕᴺ five 5\nsum = refl\n"),
            format!("{nat}from base.Sums use five\n\nabbrev wrong : Id ℕᴺ five 6\nwrong = refl\n"),
            held(
            held(
            held(
            held("without the extension", differs_from_fresh(&fresh, &cached));
            holes,
            holes: false,
            if let Some(d) = differ(&reference, &shown, ("by itself", "in the one session"))
            in_one_process.get_or_insert(shown);
            let (p, to) = (e.path(), to.join(e.file_name()));
            let (r, f) = both_ways(&tree, stack, *enabled);
            let (r, f) = both_ways(Path::new(tree), stack, enabled);
            let (tree, enabled) = match tree.strip_prefix("nat=") {
            let (x, y) = (spell(&x.1), spell(&y.1));
            let (x, y) = from_the_difference(&x, &y);
            let (x, y) = from_the_difference(x, y);
            let _ = std::fs::remove_dir_all(&caches);
            let _ = std::fs::remove_dir_all(tree);
            let _ = std::fs::remove_dir_all(tree);
            let again = together(&project, how.options(Some(&cache)), None);
            let before = modules_files(files.clone());
            let cache = caches.join("in-one-process");
            let cache = caches.join(way.replace(' ', "-"));
            let cached = together(&project, without.options(Some(&cache)), None);
            let copied = together(&project, without.options(Some(&on_threads)), Some(4));
            let fresh = together(&project, without.options(None), None);
            let modules_files = |mut all: BTreeMap<String, Vec<u8>>| {
            let more = "\n\nabbrev oneMoreForTheOracle : Type 1\noneMoreForTheOracle = Type 0\n";
            let more = if leg == "after edits" { more } else { "" };
            let mut names: Vec<String> =
            let name = project.libraries[part.library].name.clone();
            let on_threads = caches.join("on-threads");
            let other = caches.join("filled-without");
            let over = together(&project, how.options(Some(&other)), None);
            let shown = together(&project, how.options(Some(&cache)), jobs);
            let spell = |s: &Option<String>| s.clone().unwrap_or_else(|| "(not elaborated)".into());
            let text = match leg == "a value changed" {
            let tree = copy_of(tree, n);
            let with = together(&project, how.options(None), None);
            let without = How {
            m.stopped,
            m.stopped,
            match p.is_dir() {
            names.sort();
            natives,
            natives: none,
            natives: self.natives,
            NativeSet::none_of(registry),
            p if p.extension().is_some_and(|x| x == "antt") => all.push(p),
            p if p.is_dir() => all.extend(sources(&p)),
            r#"{"name": "all", "mounts": {"top": "top", "base": "base", "one": "one", "two": "two", "solo": "solo"}}"#,
            r#"{"name": "base", "src": "."}"#.to_string(),
            r#"{"name": "mid", "src": ".", "mounts": {"base": "../base"}}"#.to_string(),
            r#"{"name": "one", "src": ".", "mounts": {"base": "../base"}}"#,
            r#"{"name": "top", "src": ".", "mounts": {"one": "../one", "two": "../two", "base": "../base"}}"#,
            r#"{"name": "top", "src": "top", "mounts": {"mid": "mid", "base": "base"}}"#
            r#"{"name": "two", "src": ".", "mounts": {"base": "../base"}}"#,
            registry.select("nat").expect("nat"),
            return Some(format!("{name}: {first} …{x}\n{second} …{y}"));
            return Some(format!("{name}: {} {first}; {} {second}", x.0, y.0));
            runs += 1;
            runs += 1;
            runs += r;
            runs += r;
            session_wanted: false,
            session_wanted: true,
            Some(format!("{name}: with no cache …{x}\nover one …{y}"))
            stack,
            stack,
            together(&project, without.options(Some(&other)), None);
            {
            }
            }
            }
            };
            };
            };
            };
        "ONE-SESSION-ORACLE: {runs} checks of a project in one session said and left what a check of each library by itself does"
        "{}, axioms {axioms:?}, rests on {:?}, warned of {:?},",
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        ("base/antt-project.json", r#"{"name": "base", "src": "."}"#),
        ("base/C.antt", "abbrev pub c : Type 1\nc = Type 0\n"),
        ("solo/antt-project.json", r#"{"name": "solo", "src": "."}"#),
        ("solo/Util.antt", "abbrev pub u : Type 1\nu = Type 0\n"),
        ("src/Lib.antt", ""),
        ("two/Util.antt", "abbrev pub v : Type 2\nv = Type 1\n"),
        (d.counters.elab_micros, d.counters.kernel_micros) = (0, 0);
        (d.reused, d.record) = (false, antt_elab::session::RecordUse::NotAsked);
        (runs, failures)
        (Some(x), Some(y)) if x != y => {
        )
        )
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        );
        );
        ..opts
        .collect()
        .collect()
        .collect();
        .collect();
        .expect("a project file");
        .expect("a project file");
        .expect("a session");
        .filter(|(_, (stands, _))| !stands.starts_with("accepted,"))
        .filter(|d| d.blame() != antt_elab::session::Blame::Nobody && !d.assumed)
        .map(|(module, _)| module)
        .map(|d| format!("{REFUSED} {} {:?} {:?}", d.name, d.status, d.errors))
        .map(|part| {
        .map(|p| (p.clone(), std::fs::read_to_string(&p).expect("text")))
        // (at the last leg before the caches are emptied: the packs of records that these runs write are their own)
        // (one that begins with `nat=` is checked with that extension enabled)
        // (two ways of checking agree on a refusal too: the shapes that [`project_of_five`] is for are there only if its texts are read)
        // (Which modules a run elaborates is compared too: both ways go over caches that hold the same. But whether refusals are kept goes by the record.)
        // a check that opens everything leaves the same bytes; one with no cache says the same
        // harmed. (A pack of records is written anew for a module that is elaborated: its keys carry the set)
        // the extension taken away, over the cache that was filled with it: as with no cache, and no module's file is
        ];
        _ => None,
        _ if x.0 != y.0 => Some(format!("{name}: {} with no cache; {} over one", x.0, y.0)),
        antt_elab::session::CheckOptions {
        common::write(path, text).expect("written");
        common::write(path, text).expect("written");
        eprintln!(
        for (n, (tree, enabled)) in trees.iter().enumerate() {
        for (p, text) in &edited {
        for (way, jobs) in [("in one process", None), ("on threads", Some(4))] {
        for e in std::fs::read_dir(from).expect("a directory").flatten() {
        for tree in more.split(':').filter(|t| !t.is_empty()) {
        for tree in natives {
        format!(
        format!(
        format!("{d:?}")
        held("all opened", compare_files(&files, &files_of(&cache)));
        held("all opened, what it says", differ(&opened, &shown, ways));
        held("with no cache", differs_from_fresh(&fresh, &shown));
        if file == "top/Wrong.antt" && !wrong {
        if holes {
        if leg == "the value put back" && !natives.is_empty() {
        if let Ok(text) = std::fs::read_to_string(root.join(file)) {
        if refused != ["two.Peek"] {
        if x.0 != y.0 {
        if x.1 != y.1 && !kept {
        internal::none(internal::in_library(&checked));
        let (file, from, to) = TELLING;
        let (mut runs, mut failures) = (0, Vec::new());
        let (none, nat) = (
        let (x, y): (Vec<_>, Vec<_>) = (a.said.keys().collect(), b.said.keys().collect());
        let _ = std::fs::remove_dir_all(errors);
        let _ = std::fs::remove_dir_all(five);
        let cache = caches.join("all-opened");
        let checked = antt_elab::session::check_library(project, lib, how.options(Some(cache)))
        let errors = project_with_errors("one-session-oracle");
        let files = files_of(&caches.join("apart"));
        let five = project_of_five("one-session-oracle");
        let fresh = together(&project, how.options(None), None);
        let holes = leg == "from nothing, holes allowed";
        let how = How {
        let how = How {
        let kept = x.0.contains(REFUSED) && x.1.is_none() != y.1.is_none();
        let more = std::env::var("ANTT_BOTH_WAYS").unwrap_or_default();
        let mut d = d.clone();
        let mut held = |what: &str, difference: Option<String>| {
        let mut in_one_process = None;
        let mut names: Vec<String> = checked.modules.iter().map(|m| m.name.clone()).collect();
        let mut trees = vec![
        let natives = [true, false].map(|wrong| project_with_natives("one-session-oracle", wrong));
        let opened = together(&project, wanted, None);
        let path = root.join(file);
        let path = root.join(file);
        let reference = apart(&project, how, &caches.join("apart"));
        let refused = not_accepted(&five, how);
        let registry = NativeRegistry::new(antt_native::ALL);
        let shown = in_one_process.expect("the first way");
        let wanted = antt_elab::session::CheckOptions {
        let ways = ("with all opened", "with modules left unopened");
        libraries,
        libraries,
        libraries.push((project.libraries[lib].name.clone(), checked.unusable, names));
        m.header_warnings
        m.rests_on,
        m.verdict().name(),
        match e.path() {
        names.sort();
        None
        places: jobs.map(|jobs| std::sync::Arc::new(Threads::new(jobs, || None).lending()) as _),
        return Some("other modules with no cache than over one".into());
        return Some(format!("of a library, {first}: {x:?}\n{second}: {y:?}"));
        return Some(format!("other modules: {x:?}\nagainst {y:?}"));
        said,
        said.extend(checked.own_modules().map(|m| (m.name.clone(), said_of(m))));
        said: modules
        std::env::temp_dir().join(format!("antt-{tag}-natives-{wrong}-{}", std::process::id()));
        std::fs::create_dir_all(path.parent().expect("a folder")).expect("folders");
        std::fs::create_dir_all(path.parent().expect("a folder")).expect("folders");
        std::fs::create_dir_all(to).expect("a directory");
        std::process::exit(1);
        trees.extend([&natives[0], &natives[1], &errors, &five].map(|tree| (tree.clone(), nat)));
        trees.extend(fixture_libraries().into_iter().map(|tree| (tree, none)));
        verdicts: modules
        verdicts: Said::new(),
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
        }
        }
        }
        }
        })
        };
        };
        };
        };
    "a value changed",
    "after edits",
    "from nothing",
    "from nothing, holes allowed",
    "nothing changed",
    "the edits undone",
    "the value put back",
    (a.said.iter().zip(b.said.values())).find_map(|((name, x), y)| {
    (fresh.iter().zip(cached.values())).find_map(|((name, x), y)| match (&x.1, &y.1) {
    (m.decls.iter())
    (runs, failures)
    (shown.said.into_iter())
    (stands(m) + &refusals(m), elaborated.then(report))
    (stands(m) + &refusals(m), elaborated.then(report))
    )
    );
    /// by module: its verdict, its axioms and its header's warnings; and, if this run elaborated it, how it stopped and each declaration's name,
    /// status and errors. What a check over a cache has in common with one that has none ([`differs_from_fresh`])
    ] {
    ] {
    all
    all
    all.remove("judged");
    all.remove("judged-with-holes");
    all.sort();
    assert!(checked.unlisted.is_none(), "{:?}", checked.unlisted);
    copy(from, &to);
    fn copy(from: &Path, to: &Path) {
    fn options(self, cache: Option<&Path>) -> antt_elab::session::CheckOptions {
    for (file, text) in [
    for (file, text) in [
    for e in std::fs::read_dir(dir).expect("a directory").flatten() {
    for leg in LEGS {
    for lib in project.check_order() {
    format!(
    holes: bool,
    if !a.said.keys().eq(b.said.keys()) {
    if !failures.is_empty() {
    if !fresh.keys().eq(cached.keys()) {
    if let Some((x, y)) = (a.libraries.iter().zip(&b.libraries)).find(|(x, y)| x != y) {
    internal::none(internal::in_library(&checked.session));
    jobs: Option<usize>,
    let (first, second) = ways;
    let (fresh, cached) = (&fresh.verdicts, &cached.verdicts);
    let (mut libraries, mut said) = (Vec::new(), Said::new());
    let (mut runs, mut failures) = (0, Vec::new());
    let (runs, failures) = antt_terms::with_large_stack(|stack| {
    let _ = std::fs::remove_dir_all(&caches);
    let _ = std::fs::remove_dir_all(&caches);
    let _ = std::fs::remove_dir_all(&root);
    let _ = std::fs::remove_dir_all(&root);
    let _ = std::fs::remove_dir_all(&to);
    let axioms = antt_elab::session::axioms_of(std::slice::from_ref(m));
    let axioms: Vec<String> = axioms.iter().map(|a| a.whole_name()).collect();
    let caches = std::env::temp_dir().join(format!("antt-one-session-{}", std::process::id()));
    let checked = antt_elab::session::check_project(project, &project.check_order(), opts)
    let decls = (m.decls.iter()).map(|d| format!("{} {:?} {:?}", d.name, d.status, d.errors));
    let decls = m.decls.iter().map(|d| {
    let edited: Vec<(PathBuf, String)> = (sources(root).into_iter().step_by(7))
    let elaborated = m.origin.taken_from_its_file().is_none();
    let elaborated = m.origin.taken_from_its_file().is_none();
    let libraries = (checked.libraries.into_iter())
    let modules = &checked.session.modules;
    let mut all = seen::files_of(dir);
    let mut all = Vec::new();
    let nat = "from Prim.Native.Nat use ℕ as ℕᴺ, ◌+◌ as ◌+ᴺ◌, ◌*◌ as ◌*ᴺ◌\n";
    let opts = antt_elab::session::CheckOptions {
    let project = antt_elab::project::Project::read(&root.join(antt_elab::project::PROJECT_FILE))
    let project = antt_elab::project::Project::read(&root.join(antt_elab::project::PROJECT_FILE))
    let report = || {
    let report = || {
    let root =
    let root = std::env::temp_dir().join(format!("antt-{tag}-five-{}", std::process::id()));
    let shown = together(&project, how.options(None), None);
    let to = std::env::temp_dir().join(format!("antt-one-session-tree-{}-{n}", std::process::id()));
    libraries: Vec<OfALibrary>,
    natives: NativeSet,
    opts: antt_elab::session::CheckOptions,
    println!(
    project: &antt_elab::project::Project,
    root
    root
    said: Said,
    Shown {
    Shown {
    stack: Stack,
    to
    verdicts: Said,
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
    }
    })
    })
    });
    });
    };
    };
    };
#[derive(Clone, Copy)]
#[path = "common/seen.rs"]
) -> Shown {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//!
//!
//!
//!
//!
//! (`check_library`), which is how `antt check DIR` worked before.
//! `antt check DIR` checks all the libraries of a project in ONE session (`antt_elab::session::check_project`).
//! `ANTT_BOTH_WAYS`, a list of folders with a colon between them, adds trees to those of the repository. It is for the large
//! A program of its own, not a libtest harness: its cases run one after another, each on many threads.
//! and cache bytes), and one with no cache at all (the same verdicts and errors).
//! check in one process is also held to two more: one that opens everything and reads every file whole (the same reports
//! Each tree goes through [`LEGS`], both ways, each way over a cache directory of its own. The one session is run on one
//! extension is taken away over the cache that was filled with it, put back, and enabled over a cache that was filled without it.
//! is what a check of each library by itself says and leaves, dependencies first, each in a session of its own
//! libraries beside it. One that is written `nat=FOLDER` is checked with that extension enabled.
//! One leg changes a native value that other modules read. And once that is put back the
//! ones, with `cargo test --release`. Such a tree is edited where it lies, and put back: its project file may list
//! THE CONTRACT: what it says of each module, and what it leaves in the cache directory, byte for byte,
//! The one-session oracle.
//! These checks may leave modules unopened, and then read of a cached file its head alone. So the
//! thread and again on four.
//! two more that are made for it ([`project_with_natives`]). There a module may be left unopened as without an extension.
//! UNDER A NATIVE EXTENSION two of the made-up trees go through the same again with `nat` enabled, and
/// [`seen::files_of`] without the records of what was judged. Such a file goes by the session's shape: which library is the session's own stands in its key, and in what a
/// A copy of the tree at `from` under the temporary directory, to edit.
/// a file be LEFT which should not be taken.
/// A module's verdict, the axioms that it declares as the run's list has them ([`antt_elab::session::axioms_of`]), those that it rests on, and what its header is
/// A project of five libraries, written under the temporary directory afresh, with the shapes that one session first
/// A project of three libraries for a run under `nat`, written under the temporary directory afresh. `base.Sums` has a
/// All in one session, under `opts`.
/// answers. `base.Plain` imports no extension. `mid.Over` imports the extension and `base.Sums`; `mid.Beside` reaches a
/// are put back; after a value that other modules read has changed ([`TELLING`]), and after it is put back; and from nothing
/// at every number of jobs, and antt-elab's `tests/standing.rs` in two directories.)
/// By module: its verdict, its axioms and its header's warnings ([`stands`]); and, if this run elaborated it, how it stopped and every field of every
/// decides how many steps an implicit argument takes to solve. It is `a`, since `one` stands over `base`, though `b`'s module stands
/// declaration's report but the two wall-clock counters and what says where a declaration came from.
/// declare: it is refused, though the session holds that module. In `one.Uses`, which of `a` and `b` conversion unfolds first
/// Each library by itself, dependencies first. Of a module, what its OWN library's session says.
/// Every `.antt` file under `dir`, sorted.
/// files would say yes where a run with no cache says no. (A tree that has no such file goes through that leg unchanged:
/// first opens what it reaches. Without it a run with nothing changed opens nothing: only there does a fault show that lets
/// From nothing; again with nothing changed; after every seventh file has got one more declaration; after those files
/// group that is installed from its record states the steps of the run that recorded it.)
/// higher over what it imports than `a`'s does: so a module's rank must go by its library in the one session too.
/// How a tree is checked: on which stack, whether holes are allowed, which native extensions are enabled.
/// In [`project_with_natives`]: a file, a text in it, and what the leg "a value changed" puts in its place. The module itself
/// line says of a module's library; and a check that opens everything makes none. So the roads of this oracle are not to leave it alike. (`schedule_oracle.rs` holds it to the same bytes
/// module that imports the extension and imports none itself. `top.All` reaches both of `mid`'s. With `wrong`, `top.Wrong` states a
/// modules reported for it.
/// native sum that nothing in its own module holds to a value ([`TELLING`]); `base.Pins` and `mid.Over` do, by native
/// none of the repository's has one.)
/// Of a library: its name, the files under its source root that are no modules, each with why, and the names of the
/// puts into one kernel. `one` and `two` both rest on `base` and not on each other, and each has a `Util` of its own. `top`
/// rests on all three. `solo` rests on nothing, and has a `Util` too. `two.Peek` imports `one.Util`, which `two` does not
/// stays accepted. What its readers recorded of it goes stale, and two of them become false: a run that took their cached
/// sum that is false but in the leg "a value changed". So no run finds a cached file that holds for it: each elaborates it, and
/// that both elaborated, in how it stopped and in each declaration's name, status and errors. (Steps are not held: a
/// The differences that the tree at `root` shows with the extensions `natives` enabled, and how many comparisons were made.
/// The first difference between a check with no cache and one over a cache: in a module's verdict, its axioms and its header's warnings, and, of a module
/// The first difference between two ways of checking, which `ways` names.
/// The modules of the project at `root` that a check with no cache does not accept.
/// warned of beside unused leaves. A run says all four of every module, also of one that it loaded or left unopened.
/// What a run says of a module's own refusals, also where the record of what was judged kept them.
/// What a way of checking showed: of each library, in the order checked, and of each module.
/// with holes allowed.
];
const LEGS: [&str; 7] = [
const REFUSED: &str = "\nrefused:";
const TELLING: (&str, &str, &str) = ("base/Sums.antt", "2 +ᴺ 3", "2 +ᴺ 4");
fn apart(project: &antt_elab::project::Project, how: How, cache: &Path) -> Shown {
fn both_ways(root: &Path, stack: Stack, natives: NativeSet) -> (usize, Vec<String>) {
fn copy_of(from: &Path, n: usize) -> PathBuf {
fn differ(a: &Shown, b: &Shown, ways: (&str, &str)) -> Option<String> {
fn differs_from_fresh(fresh: &Shown, cached: &Shown) -> Option<String> {
fn files_of(dir: &Path) -> BTreeMap<String, Vec<u8>> {
fn main() {
fn not_accepted(root: &Path, how: How) -> Vec<String> {
fn project_of_five(tag: &str) -> PathBuf {
fn project_with_natives(tag: &str, wrong: bool) -> PathBuf {
fn refusals(m: &ModuleReport) -> String {
fn said_of(m: &ModuleReport) -> (String, Option<String>) {
fn sources(dir: &Path) -> Vec<PathBuf> {
fn stands(m: &ModuleReport) -> String {
fn together(
fn verdicts_of(m: &ModuleReport) -> (String, Option<String>) {
impl How {
mod common;
mod seen;
struct How {
struct Shown {
type OfALibrary = (String, Vec<(PathBuf, String)>, Vec<String>);
type Said = BTreeMap<String, (String, Option<String>)>;
type Stack = antt_terms::StackBudget;
use antt_elab::session::{ModuleReport, Threads};
use antt_terms::native::{NativeRegistry, NativeSet};
use seen::*;
use std::collections::BTreeMap;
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
}
}
}
}
}
}
}
