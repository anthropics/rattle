















                    .display()
                    .expect("held")
                    .expect("held")
                    .expect("under dir")
                    .strip_prefix(dir)
                    .to_hex(),
                    .to_hex(),
                    .to_string();
                    d.record = antt_elab::session::RecordUse::NotAsked;
                    d.reused = false;
                "iface {} body {} levels {} mentions {:?}",
                "{:?} {:?} {:?} {:?} {:?}",
                (d.counters.elab_micros, d.counters.kernel_micros) = (0, 0);
                (g.def(d)).map(|d| antt_text::digest::unfold_rank_read(d.unfold_rank >> 64))
                .starts_with(canon(root))
                // (the module's number: within a module only the order counts, which the files hold)
                d.level_params,
                d.trace.reads.iter().map(read).collect();
                dirs.push(p);
                format!("{d:?}")
                format!("{what} {name}:\n    reference: …{x}…\n    this run:  …{y}…")
                g.body_hash(g.lookup(&d.name).expect("held"))
                g.iface_hash(g.lookup(&d.name).expect("held"))
                if !provenance {
                let (x, y) = from_the_difference(x, y);
                let bytes = std::fs::read(&p).unwrap_or_else(|e| panic!("{}: {e}", p.display()));
                let mut d = d.clone();
                let name = p
                m.origin, m.checked_file, m.file, m.path, m.library
                mentioned(d)
                out.insert(name, bytes);
                }
            "-u/K",
            "-u/L",
            "A",
            "abbrev Path : (A : Type 0) → A → A → Type 0\nPath A a b = (j : 𝕀) → A [ j = 0 ↦ a | j = 1 ↦ b ]\n\nabbrev g : (A : Type 0) (i : 𝕀) {x : A} → (Path A x x → [ i = 0 ] → A) → Path A x x → A\ng A i f y = y 0\n\nabbrev pub q : (A : Type 0) (a : A) (i : 𝕀) → A\nq A a i = g A i (λ p. p 0) (λ j. hcom 0 1 a [ i = 0 ↦ z. a | i = 1 ↦ z. a ])\n",
            "B",
            "C",
            "D",
            "data Wrap : Type 0 where\n  wrap : Type 0 → Wrap\n\nrecord Big : Type 0 where\n  big : Type 0\n\npub data Later : Type 0 where\n  later : Later\n",
            "E",
            "F",
            "from t.A use Bool, true, false, not\n\nabbrev pub good : Bool\ngood = not true\n\nabbrev pub bad : Id Bool true false\nbad = refl\n",
            "from t.A use Bool, true, false\nfrom t.B use good, bad\n\nabbrev pub d1 : Bool\nd1 = good\n\nabbrev pub d2 : Id Bool true false\nd2 = bad\n",
            "from t.A use Bool, Unit\nfrom t.D use d1\nfrom t.E use e1\n\nabbrev pub f1 : Bool\nf1 = d1\n\nabbrev pub f2 : Unit\nf2 = e1\n",
            "from t.A use Bool\nfrom t.B use good\nfrom u.K use k\n\nabbrev pub l : Bool\nl = good\n",
            "from t.A use Unit, Empty\nfrom t.C use c\n\nabbrev pub e1 : Unit\ne1 = c\n\nabbrev pub e2 : Empty\ne2 = c\n\nabbrev pub e3 : Unit\ne3 = nowhere\n",
            "from t.A use Unit, tt\n\nabbrev pub c : Unit\nc = tt\n",
            "from t.A use Unit, tt\n\nabbrev pub n : Unit\nn = tt\n",
            "from t.A use Unit, tt\nfrom t.G use g\n\nabbrev pub h : Unit\nh = tt\n",
            "from t.A use Unit\nfrom t.C use c\n\nabbrev pub k : Unit\nk = c\n",
            "from t.C use c\nfrom t.A use Unit\n\nabbrev pub i : Unit\ni = c\n",
            "from t.P use Later, later\nfrom t.Q use q\n\nabbrev pub r : (i : 𝕀) → Later\nr i = q Later later i\n",
            "H",
            "I",
            "N",
            "P",
            "pub data Empty : Type 0 where\n\npub data Unit : Type 0 where\n  tt : Unit\n\npub data Bool : Type 0 where\n  true false : Bool\n\nabbrev pub not : Bool → Bool\nnot true = false\nnot false = true\n",
            "Q",
            "R",
            "sources parsed {}; packs unwritten {:?}; unusable {:?}; trust, but for what is on trust {trust:?}",
            "the cache directories hold other files: {} against {} (only the reference's: {}; only this run's: {})",
            "use t.N.S\n\nabbrev pub x : (N : Type 0) → N → N\nx N a = ?\n",
            "verdict {}; axioms {:?}; rested on {:?}",
            "where the reference has {what} {an} this run has {bn}"
            "X",
            "{origin} stopped {:?} unused {:?} warned of {:?}\n{}",
            "{} {what}(s) against {}: {whose} {extra}",
            (a, "only the reference has")
            (b, "only this run has")
            (d.name.to_string(), came)
            (ItemRef::Data(x), _) => g.data_hash(x),
            (ItemRef::Def(d), _) => g.iface_hash(d),
            (ItemRef::Def(d), ReadKind::Body) => g.body_hash(d),
            (ItemRef::Def(d), ReadKind::Rank) => {
            (ItemRef::Record(x), _) => g.record_hash(x),
            (t.axioms().iter().map(|a| a.whole_name())).collect::<Vec<_>>(),
            )
            ),
            .collect(),
            .collect(),
            .collect();
            .collect();
            .filter(|m| m.origin.taken_from_its_file().is_none())
            .map(String::as_str)
            .map(|d| {
            .map(|m| (m.name.clone(), spell(m, false)))
            .map(|m| (m.name.clone(), spell(m, true)))
            .take(3)
            // (this field counts the threads BESIDE the calling one: `-j N` gives it N - 1)
            a.len(),
            a.len(),
            antt_elab::session::Verdict::of_file(&[], None, &t.modules).name(),
            b.len()
            b.len(),
            canon(project.libraries[lib].src().expect("a library of files"))
            decls.join("\n")
            dir: dir.to_path_buf(),
            format!(
            format!(
            format!("data {}", sorts.join(" | ")),
            format!("definition {}", d.name),
            format!("hash {}", g.data_hash(d.id).expect("held").to_hex()),
            format!("hash {}", g.record_hash(r.id).expect("held").to_hex()),
            format!("record {}", r.name),
            if p.is_dir() {
            ItemRef::Data(d) => format!("data {}", g.data(d).expect("held").sorts[0].name),
            ItemRef::Def(d) => format!("definition {}", g.def(d).expect("held").name),
            ItemRef::Record(r) => format!("record {}", g.record(r).expect("held").name),
            let came = format!("{:?} reads {reads:?}", d.admission);
            let p = e.unwrap_or_else(|e| panic!("{}: {e}", d.display())).path();
            let reads: std::collections::BTreeSet<String> =
            m.header_warnings,
            m.stopped,
            m.unused,
            None => format!("src/{module}.antt"),
            None => format!("{what} {name}: one of the two says more at its end"),
            only(a, b),
            only(b, a)
            return None;
            Some((x, y)) => {
            Some(module) => format!("src-u/{module}.antt"),
            String::new()
            t.axioms_rested_on()
            t.sources_parsed, t.packs_unwritten, t.unusable
            threads: threads - 1,
            }
            }
            }
            } else {
            })
        "only {} fixture libraries under {}: have they moved?",
        "the run wrote no cache directory at {}",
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
        ("G", "from t.A use Unit;\n\npub g : Unit\n"),
        ("J", "abbrev j : (A : Type 0) → A → A\nj A x = ?\n"),
        ("N/S", "from t.A use Unit\n"),
        )
        )
        )
        )
        ));
        ));
        ));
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
        .collect()
        .collect();
        .collect();
        .filter(|&lib| {
        .filter(|p| p.join(antt_elab::project::PROJECT_FILE).exists())
        .find(|((_, x), y)| x != y)
        .flatten()
        .map(|((n, _), _)| format!("the cache file {n} has other bytes"))
        .map(|d| {
        .map(|e| e.path())
        .unwrap_or_else(|e| panic!("{}: {e}", fixtures.display()))
        // (a false statement beside a true one)
        // (a hole under a binder spelled like a module that stands in the session, unreached)
        // (all admitted. The elaborator's first candidate for `q` has a copy of the `hcom` under i = 0,
        // (and like one of which it reaches only a part that has no item)
        // (does not parse, and who imports it)
        // (ill typed; a name that is not in scope)
        // (nobody listens; that a listener moves nothing of what is seen here: antt-elab's `tests::progress`, and a case of walks_oracle.rs)
        // (rests on what was not admitted)
        // (the second library)
        // (two fields too large for their universes: the elaborator leaves that to the kernel, which
        // (uses items of P and Q, so that a term mentions items admitted after the refused candidates)
        // (with the `mod` line that makes it a module, from each library's root down)
        // refuses both declarations)
        // spending an id: the only definition that it refuses in this project. The second has `[]` there)
        // where its i = 1 tube can never hold and the kernel accepts only `[]`. The kernel refuses it,
        allow_holes,
        axioms: Default::default(),
        by_statement: true,
        cache: cache.map(|(dir, threads)| antt_elab::session::Cache {
        cache_below: Vec::new(),
        cached: count(&|o| matches!(o, ModuleOrigin::SourceCached)),
        carry: None,
        computed_types: false,
        crate::common::write(root.join(file), text).expect("written");
        dir.display()
        dir.is_dir(),
        fixtures.display()
        folds: None,
        for e in std::fs::read_dir(&d).unwrap_or_else(|e| panic!("{}: {e}", d.display())) {
        for_a_report: false,
        format!(
        format!("{name:?} {:?} {:?}", r.kind, kept.expect("held"))
        heads: None,
        ids: [g.defs().len(), g.datas().len(), g.records().len()],
        if at == bt {
        implicits_shown: false,
        interfaces: Default::default(),
        item_encoder: Default::default(),
        items,
        keeps_files: |_| true,
        keeps_records: |_, _| true,
        kernel: None,
        ledger,
        let (longer, whose) = if a.len() > b.len() {
        let decls: Vec<String> = (m.decls.iter())
        let extra = &longer[a.len().min(b.len())].0;
        let file = match module.strip_prefix("-u/") {
        let kept = match (r.item(), r.kind) {
        let line = (at.lines().zip(bt.lines())).find(|(x, y)| x != y);
        let mut names: Vec<String> = d.mentions.iter().map(named).collect();
        let name = g.items().name_of(r.item());
        let origin = if provenance {
        let sorts: Vec<&str> = d.sorts.iter().map(|s| &*s.name).collect();
        let v: Vec<&str> = (x.keys().filter(|n| !y.contains_key(*n)))
        library: library.to_string(),
        limits: antt_terms::store::Limits::on(stack),
        lists_tactics: |_| false,
        loaded: count(&|o| o.taken_from_its_file().is_some()),
        match *r {
        modules: (t.modules.iter())
        names
        names.sort();
        natives: Default::default(),
        no_advice: false,
        normal_form_of: None,
        on_trust: on_trust.iter().map(|name| name.to_string()).collect(),
        parts_of_the_goal: Vec::new(),
        passes: Vec::new(),
        places: None,
        progress: None,
        record_info: false,
        rests_on: format!(
        return Some(format!(
        return Some(format!(
        return Some(format!(
        session: format!(
        session_wanted: true,
        shows_goals: |_, _| true,
        Some(match line {
        std::fs::create_dir_all(root.join(dir)).expect("a directory");
        trees.len() >= 5,
        trees.len(),
        types_within: None,
        use antt_terms::globals::ItemRef;
        use antt_terms::globals::ItemRef;
        use antt_terms::trace::ReadKind;
        v.join(", ")
        verdicts: (t.modules.iter())
        whole_types: None,
        |f: &dyn Fn(&ModuleOrigin) -> bool| t.modules.iter().filter(|m| f(&m.origin)).count();
        }
        }
        }
        } else {
        } else {
        })
        })
        })
        }),
        };
        };
        };
        };
    (0..project.libraries.len())
    (a.iter().zip(b)).find_map(|((name, at), (_, bt))| {
    (a.iter().zip(b.values()))
    (cut(a), cut(b))
    (s.items, s.ledger, s.on_trust, s.ids) = (Vec::new(), Vec::new(), Vec::new(), [0; 3]);
    );
    );
    // (A read goes by its name too, with its kind and what a cache would keep beside it: the hash of what was
    // (By name: an id is one session's own number, and a candidate that the kernel refused still
    // (it goes by admission, and modules that are walked side by side come in in another order)
    // (one whose body was left in its file is like an item that was)
    // (Sorted by those names: the kernel keeps the list by id.)
    // and another run loads that module from what a copy handed back, every later item has a
    // different id in the two runs. Names are unique in a session. A data declaration goes by its
    // first sort, as the kernel's traces name it.)
    // read, or the rank.)
    // uses one up. So where one run elaborates a module and the kernel refuses a first try in it,
    /// alone, so they are to be the same whatever a run elaborated, loaded or left unopened
    /// check read
    /// definitions, then data declarations, then records, each kind in installation order
    /// every field of every declaration's report but the two wall-clock counters, a declaration a line
    /// for the module.)
    /// how many ids the kernel has issued to definitions, data declarations and records, counting the ids
    /// how many modules the run wrote to the cache whole, and how many it loaded from it, whole or in part. (A file in part may serve its module's readers alone, and is then never loaded
    /// its place, how it stopped, which leaves of its `use` lines nothing uses, what else its header is warned of, and
    /// per definition, in the same order: how it came in (checked, assumed, on trust) and what its
    /// per module in the order reported: where it came from, what the run made of its checked file,
    /// run elaborated from source
    /// takes no id for the candidates that were refused when it was elaborated
    /// that hold no item (a refused candidate or a withdrawn item uses one up). A module that is loaded
    /// the run's verdict and its list of axioms, by their whole names ([`antt_elab::session::LibraryChecked::axioms`]). They go by the reports
    /// the same without what says where a module or a declaration came from, of the modules this
    /// what else the session says of the run as a whole
    /// what no kernel of the run has checked
    ] {
    a: &[(String, String)],
    a: &BTreeMap<String, Vec<u8>>,
    allow_holes: bool,
    antt_elab::session::CheckOptions {
    assert!(
    assert!(
    b: &[(String, String)],
    b: &BTreeMap<String, Vec<u8>>,
    cache: Option<(&Path, usize)>,
    crate::common::lay_project(&root, project);
    for (module, text) in [
    for dir in ["src/N", "src-u"] {
    if !a.keys().eq(b.keys()) {
    if a.len() != b.len() {
    if let Some(((an, _), (bn, _))) = order {
    items.extend((g.records().iter().flatten()).map(|r| {
    items.extend(g.datas().iter().flatten().map(|d| {
    items.extend(g.defs().iter().flatten().filter(whole).map(|d| {
    let _ = std::fs::remove_dir_all(&root);
    let canon = |p: &Path| std::fs::canonicalize(p).unwrap_or_else(|_| p.to_path_buf());
    let count =
    let cut = |s: &str| -> String { s.chars().skip(same.saturating_sub(60)).take(240).collect() };
    let fixtures = antt_root().join("fixtures/surface/libraries");
    let g = &t.globals;
    let ledger = (g.defs().iter().flatten())
    let mentioned = |d: &antt_terms::globals::Def| {
    let mut dirs = vec![dir.to_path_buf()];
    let mut items: Named = Vec::new();
    let mut out = BTreeMap::new();
    let mut trees: Vec<_> = std::fs::read_dir(&fixtures)
    let mut trust = t.globals.trust_report();
    let named = |r: &antt_terms::globals::ItemRef| {
    let on_trust = std::mem::take(&mut trust.on_trust);
    let only = |x: &BTreeMap<String, Vec<u8>>, y: &BTreeMap<String, Vec<u8>>| {
    let order = (a.iter().zip(b)).find(|((an, _), (bn, _))| an != bn);
    let project = r#"{ "name": "u", "src": "src-u", "mounts": { "t": "src" } }"#;
    let read = |r: &antt_terms::trace::Read| {
    let root = std::env::temp_dir().join(format!("antt-errors-{tag}-{}", std::process::id()));
    let same = a.chars().zip(b.chars()).take_while(|(x, y)| x == y).count();
    let spell = |m: &antt_elab::session::ModuleReport, provenance: bool| {
    let whole = |d: &&antt_terms::globals::Def| d.body != antt_terms::globals::DefBody::Withheld;
    out
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
    pub cached: usize,
    pub ids: [usize; 3],
    pub items: Named,
    pub ledger: Named,
    pub library: String,
    pub loaded: usize,
    pub modules: Named,
    pub on_trust: Vec<String>,
    pub rests_on: String,
    pub session: String,
    pub verdicts: Named,
    root
    s
    Seen {
    stack: antt_terms::StackBudget,
    trees
    trees.sort();
    trust.assumed.sort();
    trust.native_answers.sort_by(|a, b| a.item.cmp(&b.item));
    trust.withheld.sort();
    use antt_elab::session::ModuleOrigin;
    what: &str,
    while let Some(d) = dirs.pop() {
    }
    }
    }
    }
    }
    }
    }
    }
    })
    }));
    }));
    }));
    };
    };
    };
    };
    };
#![allow(dead_code)]
#[path = "../../../antt-elab/tests/common/internal.rs"]
) -> antt_elab::session::CheckOptions {
) -> Option<String> {
) -> Option<String> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What tests/schedule_oracle.rs and tests/walks_oracle.rs compare of two runs, and how.
/// `s` without what the session holds: for a run whose caller wants nothing of the session (`CheckOptions::session_wanted`). What such a session holds of a cached module
/// A list of things by name, each with what is compared of it.
/// A project of two libraries, written under the temporary directory afresh: errors in several
/// antt's root directory.
/// candidates, and each refusal uses up an id ([`Seen::ids`]).
/// EVERY field is named, so that a new one (a thread count for elaboration, say) does not compile
/// Every file under `dir`, by its path from there, with its bytes.
/// goes by what was asked for, and by whether modules were walked on threads.
/// lists from another tree, a dependency, is compared under its own tree.)
/// modules of the one, of several kinds, with admitted modules beside, below and above them; and a
/// second library that depends on the first. In modules P and Q of the first the kernel refuses
/// The first place two lists differ, in words (`a` is the reference's); `None` if they are the same.
/// The fixture libraries (some have rejected declarations and holes).
/// The libraries of the project at `root` whose sources lie under `root`. (One that the project file
/// Two texts from a little before the first place they differ, cut short.
/// until someone has decided what this oracle does with it.
/// What one run showed of one library.
pub fn antt_root() -> PathBuf {
pub fn but_for_the_session(mut s: Seen) -> Seen {
pub fn compare_files(
pub fn files_of(dir: &Path) -> BTreeMap<String, Vec<u8>> {
pub fn first_difference(
pub fn fixture_libraries() -> Vec<PathBuf> {
pub fn from_the_difference<'a>(a: &'a str, b: &'a str) -> (String, String) {
pub fn options(
pub fn own_libraries(root: &Path, project: &antt_elab::project::Project) -> Vec<usize> {
pub fn project_with_errors(tag: &str) -> PathBuf {
pub fn seen(library: &str, t: &antt_elab::session::LibraryChecked) -> Seen {
pub mod internal;
pub struct Seen {
pub type Named = Vec<(String, String)>;
use antt_text::digest::HashedAsStored as _;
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
