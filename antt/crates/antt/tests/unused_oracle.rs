

















                                        "{leg}, {what} {name}: from nothing …{a}… and {how} …{b}…"
                                    ));
                                    .push(format!("{leg}, {what} {name}: only {how}")),
                                    found.differs.push(format!(
                                    let (a, b) = from_the_difference(from_nothing, said);
                                "{what} {name}: with the leaves …{a}… and without …{b}…"
                                None => (found.differs)
                                Some(from_nothing) => {
                                Some(from_nothing) if from_nothing == said => {}
                                }
                            "declaration",
                            "declaration",
                            "what is warned of in the header of",
                            "what is warned of in the header of",
                            &cached.lists,
                            &cached.verdicts,
                            &fresh.lists,
                            &fresh.lists,
                            &fresh.verdicts,
                            &fresh.verdicts,
                            &unasked.lists,
                            &unasked.verdicts,
                            ));
                            .filter(|name| all && !cached.contains_key(*name));
                            .keys()
                            // (the odd states are those in which the tree is as it was)
                            as_it_is.hashes.get(*name) == Some(*said)
                            ASKED,
                            ASKED,
                            differs.push(format!(
                            dir: &copied,
                            dir: cache,
                            false,
                            false,
                            format!("{leg}, {what} {name}: from nothing, and not {how}")
                            let (a, b) = from_the_difference(earlier, said);
                            match fresh.get(name) {
                            session_wanted: false,
                            session_wanted: true,
                            threads: 1,
                            threads: [1, 3][nth / 2 % 2],
                            true,
                            true,
                            UNASKED,
                            UNASKED,
                            }
                        (
                        (
                        (
                        (
                        (ASKED, "item", &fresh.hashes, &cached.hashes, true),
                        (found.differs).extend(lost.map(|name| {
                        (UNASKED, "item", &fresh.hashes, &unasked.hashes, false),
                        ),
                        ),
                        ),
                        ),
                        copy(cache, &copied);
                        for (name, said) in cached {
                        found.moved += fresh.hashes.iter().filter(|row| !same(row)).count();
                        let lost = fresh
                        let same = |(name, said): &(&String, &String)| {
                        None => differs.push(format!("{what} {name}: only without the leaves")),
                        Some(earlier) => {
                        Some(earlier) if earlier == said => {}
                        Some(Over {
                        Some(Over {
                        stack,
                        stack,
                        tree,
                        tree,
                        }
                        }
                        }));
                        }),
                        }),
                        };
                    "{}: {} leaves are called unused in one session and {} in another",
                    "{}: {} leaves are still called unused",
                    (path.to_path_buf(), [src, without, with_marks])
                    );
                    );
                    .collect();
                    .count(),
                    .filter(|(_, text)| text[plain] != text[marked])
                    .filter_map(|i| kept(line, line.item(*i), text, gone))
                    .map(|name| format!("declaration {name}: only with the leaves")),
                    .then(|| format!("from {} use {}", text(*path), inner.join(", ")))
                    // (a module that is loaded reports no admitted declaration, and the session holds no item of one that is left unopened)
                    // (over the cache as this state found it, before the other run brings it up to date)
                    ] {
                    believed += cached.believed;
                    believed_unopened += unasked.believed_unopened;
                    const ASKED: &str = "over the cache";
                    const UNASKED: &str = "over the cache with session_wanted false";
                    first.len(),
                    for (how, what, fresh, cached, all) in [
                    found.believed.push((leg, believed));
                    found.believed_unopened.push((leg, believed_unopened));
                    found.warned_unopened.push((leg, warned_unopened));
                    if (even, odd) == (marked, marked) {
                    if cache.is_dir() {
                    let _ = std::fs::remove_dir_all(&copied);
                    let cached = shot(
                    let copied = cache.with_extension("unasked");
                    let edited = (even, odd) != (plain, plain);
                    let fresh = edited.then(|| shot(tree, stack, None));
                    let fresh = fresh.as_ref().unwrap_or(as_it_is);
                    let src = std::fs::read_to_string(path).expect("a text");
                    let unasked = shot(
                    let with_marks = marked_pub(&src, unused, stack);
                    let without = without(&src, unused, stack);
                    match before.get(name) {
                    path.display(),
                    path.display(),
                    std::fs::write(path, &text[[even, odd][n % 2]]).expect("written");
                    unused.len()
                    unused.len()
                    warned_unopened += unasked.warned_unopened;
                    }
                    }
                    }
                    }
                "{}{}{}",
                (!inner.is_empty())
                ("as it was", plain, plain),
                ("cold", plain, plain),
                ("declaration", &before.decls, &after.decls),
                ("item", &before.items, &after.items),
                ("warm", plain, plain),
                ("with every other file's leaves off", off, plain),
                ("with every other file's lines marked", marked, plain),
                ("with the leaves back", plain, plain),
                ("with the leaves off", off, off),
                ("with the lines marked", marked, marked),
                ("with the marks off", plain, plain),
                ("with the other files' leaves off", plain, off),
                ("with the other files' lines marked", plain, marked),
                ("with those leaves back", plain, plain),
                ("with those marks off too", plain, plain),
                ("with those marks off", plain, plain),
                (shot.decls).insert(format!("{name}: {}: {}", m.name, d.name), said);
                (shot.verdicts).insert(format!("{name}: {}: {}", m.name, d.name), said);
                ));
                ));
                .collect();
                .collect();
                .filter(|(_, shot)| !shot.unused.is_empty())
                .map(|(path, unused)| (&**path, &**unused))
                .map(|(path, unused)| {
                .map(|tree| (tree, shot(&tree.0, stack, None)))
                .unzip();
                // (one name for one file, by whichever project's road it was come to)
                // (with the words of a refusal, which say what went wrong where a leaf was needed after all)
                alias,
                alias.map_or(String::new(), |(_, name)| format!(" as {}", text(name)))
                believed: Vec::new(),
                believed_unopened: Vec::new(),
                differs.push(format!(
                differs.push(format!(
                differs: Vec::new(),
                for ((tree, cache), as_it_is) in trees.iter().zip(&as_it_is) {
                for (n, (path, text)) in texts.iter().enumerate() {
                for (name, said) in after {
                if leg != "cold" {
                let (library, rest) = name.split_once(": ").expect("a library");
                let (mut believed, mut believed_unopened, mut warned_unopened) = (0, 0, 0);
                let from = src[..start].rfind('\n').map_or(0, |at| at + 1);
                let inner: Vec<String> = (items.iter())
                let path = std::fs::canonicalize(path).expect("a file");
                let refusal = d.errors.first().map(|e| e.message.finding());
                let said = format!("{:?} {:?} {refusal:?}", d.status, d.steps);
                let said = format!("{:?} {refusal:?}", d.status);
                let to = src[end..].find('\n').map_or(src.len(), |at| end + at + 1);
                lost.filter(own)
                marked: (texts.iter())
                moved: 0,
                out.replace_range(from..to, "");
                path,
                rest.starts_with(&format!("{library}."))
                shot.unused.push((path, m.unused.clone()));
                src.replace("unfoldable from Cc use Dd.ee, Dd.ff, gg\n", ""),
                src.replace("use Dd.ee, Dd.ff, gg", "use gg"),
                syntax,
                syntax.map_or(String::new(), |word| text(word) + " "),
                text(*path),
                vec!["Dd.ee", "Dd.ff", "gg"],
                vec!["Dd.ee", "Dd.ff"],
                warned_unopened: Vec::new(),
                }
                }
                }
                }
                })
            "lib",
            "lib/native",
            "lib/native-text",
            "library {name}: the check started over: a file of an honest cache that it had left unopened could not be loaded when it was wanted"
            "port/collections",
            "port/cubical",
            "port/seplogic",
            "PREMISE: {leg}, no module was taken from its checked file with a list of unused leaves that is not empty, so no such list was believed: {believed:?}"
            "PREMISE: {leg}, the run with session_wanted false left no module unopened whose header is warned of a name that a member covers (fixtures/surface/libraries/shared-names has such headers), so no such warning was taken from a file's head: {warned_unopened:?}"
            "PREMISE: {leg}, the run with session_wanted false left no module unopened with a list of unused leaves that is not empty, so no list was taken from a file's head: {believed_unopened:?}"
            && line.leaves(false, false).iter().any(called_unused)
            (
            (
            (shot.hashes).insert(format!("{name}: the number of {}", d.name), number);
            (shot.hashes).insert(format!("{name}: {item}"), said.clone());
            (shot.lists).insert(format!("{name}: {}", m.name), warned_of);
            (vec!["Bb"], src.replace("use Bb\n", "")),
            (vec!["ii"], src.replace("use ii,\n  jj", "use jj")),
            (vec!["yy as zz"], src.replace("use xx, yy as zz", "use xx")),
            (vec![], src.to_string()),
            )),
            ),
            ),
            );
            ..options(stack, cache.map(|over| (over.dir, over.threads)), false)
            .any(|leaf| leaf.start == toks.span(path).start)
            .cloned()
            .cloned()
            .collect::<Vec<_>>()
            .collect::<Vec<_>>()
            .enumerate()
            .into_iter()
            .iter()
            .iter()
            .iter()
            .join("\n")
            .join("\n")
            .take(30)
            .take(30)
            // (a library's own declarations are all there still)
            // (a tree in whose sessions nothing is called unused has nothing to edit)
            // (its module's)
            // (with the marks before the word, and the end of the line)
            // A leg: its name, the text that every other file gets, beginning with the first, and the text of the rest. (A checked file is believed for
            // each file's text: as it is, with the leaves off, with the marks
            // has the text of the leg before: between two edits the tree is as it was.)
            // the very text that it was written for, and the cache holds one for each module. So a list that is not empty is believed only of a file that
            ]
            ] {
            assert_eq!(without(src, &places, stack), expected, "{unused:?}");
            believed.iter().any(|(l, n)| *l == leg && *n > 0),
            believed_unopened.iter().any(|(l, n)| *l == leg && *n > 0),
            checked.first_attempt.is_none(),
            continue;
            d = cst.decl(*inner);
            differs.extend(
            end: start + leaf.len() as u32,
            false => drop(std::fs::copy(&path, &there).expect("copied")),
            for (nth, (leg, even, odd)) in [
            for (path, unused) in &after.unused {
            for (what, before, after) in [
            for d in &m.decls {
            found
            if first != unused {
            if let Some(path) = m.path.as_ref().filter(|_| !m.unused.is_empty()) {
            let (plain, off, marked) = (0, 1, 2);
            let (trees, as_it_is): (Vec<&(PathBuf, PathBuf)>, Vec<Shot>) = (trees.iter())
            let after = shot(tree, stack, None);
            let by_file: BTreeMap<&Path, &[Span]> = (as_it_is.iter().flat_map(|shot| &shot.unused))
            let first = *by_file.entry(path).or_insert(unused);
            let loaded = m.origin.taken_from_its_file().is_some();
            let lost = (before.decls.keys()).filter(|name| !after.decls.contains_key(*name));
            let mut found = OverACache {
            let number = (d.unfold_rank >> 64).to_string();
            let own = |name: &&String| {
            let places: Vec<Span> = unused.iter().map(|leaf| at(leaf)).collect();
            let row = shot.items.entry(format!("{name}: {item}")).or_default();
            let src = std::fs::read_to_string(path).expect("a text");
            let texts: Vec<(PathBuf, [String; 3])> = (by_file.into_iter())
            let under = tree.strip_prefix(&root).expect("under antt's root");
            let under = tree.strip_prefix(&root).expect("under antt's root");
            let unopened = matches!(&m.checked_file, antt_elab::session::CheckedFile::Held(how) if how.unopened());
            let warned_of = format!("{:?} {:?}", m.unused, m.header_warnings);
            lines.push(line);
            natives: antt_terms::native::NativeSet::none_of(registry),
            None => {
            out.insert_str(toks.span(line.span_tokens().0).start as usize, "pub ");
            row.push('\n');
            row.push_str(&said);
            session_wanted: cache.is_none_or(|over| over.session_wanted),
            shot.believed += usize::from(loaded && !m.unused.is_empty());
            shot.believed_unopened += usize::from(unopened && !m.unused.is_empty());
            shot.warned_unopened += usize::from(unopened && !m.header_warnings.is_empty());
            Some(line) => out.replace_range(start..end, &line),
            start,
            std::fs::write(path, without(&src, unused, stack)).expect("written");
            taken += unused.len();
            toks.span(first).start as usize,
            toks.span(last).end as usize,
            true => copy(&path, &there),
            under.display().to_string()
            under.display().to_string()
            UseTree::Group { path, items, .. } => {
            UseTree::Leaf {
            UseTree::Leaf { path, .. } if gone(*path) => None,
            warned_unopened.iter().any(|(l, n)| *l == leg && *n > 0),
            {
            }
            }
            }
            }
            }
            }
            }
            }
            } => Some(format!(
            };
            };
        "antt-unused-oracle-cache-{tag}-{}",
        "as it was",
        "ports",
        "PREMISE: lines were marked in {marked} files (at least 5 were to be), and in a run from nothing that moved {moved} hashes, mentions or numbers in the unfolding order (some were to move): the oracle has nothing to go by"
        "PREMISE: {taken} leaves were taken off, and at least {at_least} were to be: the oracle has nothing to go by"
        "UNUSED-ORACLE: over a cache: lines marked in {marked} files, which moved {moved} hashes, mentions or numbers; modules taken from their files with a list that is not empty: {believed:?}; left unopened with such a list, with session_wanted false: {believed_unopened:?}; and nothing differs from a run from nothing"
        "UNUSED-ORACLE: {} difference(s) after {taken} leaves that antt calls unused were taken off their `use` lines. Such a leaf is one that nothing leans on, and its line counts for no module's place in the unfolding order:\n{}",
        "UNUSED-ORACLE: {} difference(s) between a run over a cache and a run from nothing, after edits to `use` lines that hold leaves which antt calls unused. What a checked file states of such leaves counts for its module's place in the unfolding order:\n{}",
        "warm",
        "with every other file's leaves off",
        "with every other file's lines marked",
        "with the other files' leaves off",
        "with the other files' lines marked",
        "with those leaves back",
        "with those marks off too",
        "with those marks off",
        &[
        (taken, differs)
        );
        );
        );
        );
        );
        .collect();
        .collect();
        .collect();
        .expect("a project file");
        .map(|(n, tree)| (base.join(tree), base.join(format!("cache-{n}"))))
        .map(|tree| {
        .map(|tree| {
        // (a check that starts over asks for the session, so a run that was not to ask would be the other run over again, in silence)
        // (a module of one tree is met again as a dependency of another's: it is to have the same list there)
        // (as in `antt check` with no flag, the native extensions that are enabled are those that the project file names)
        0,
        ] {
        ],
        antt_terms::with_large_stack(move |stack| {
        assert!(
        assert!(
        assert!(
        assert!(
        believed,
        believed: 0,
        believed_unopened,
        believed_unopened: 0,
        copy(&antt_root().join(tree), &base.join(tree));
        copy(&antt_root().join(tree), &base.join(tree));
        decls: BTreeMap::new(),
        differs
        differs
        differs,
        differs.is_empty(),
        differs.is_empty(),
        differs.len(),
        differs.len(),
        for (item, said) in &seen.items {
        for (item, said) in seen.items.into_iter().chain(seen.ledger) {
        for (path, unused) in before.iter().flat_map(|shot| &shot.unused) {
        for (path, unused) in by_file {
        for (tree, before) in trees.iter().zip(&before).filter(|_| taken > 0) {
        for (unused, expected) in [
        for d in checked.globals.defs().iter().flatten() {
        for m in &checked.modules {
        gone: &dyn Fn(antt_elab::token::TokIx) -> bool,
        hashes: BTreeMap::new(),
        holds(tag, &[tree], 0);
        if !leaves.iter().any(|leaf| gone(leaf.path)) {
        if let Decl::Use(line) = cst.decl(*d)
        if let Decl::Use(line) = d {
        internal::none(internal::in_library(&checked));
        items: BTreeMap::new(),
        let (first, last) = line.span_tokens();
        let (mut taken, mut differs) = (0, Vec::new());
        let (path, there) = (entry.path(), to.join(entry.file_name()));
        let (start, end) = (
        let at = toks.span(leaf.path).start;
        let before: Vec<Shot> = trees.iter().map(|tree| shot(tree, stack, None)).collect();
        let checked = antt_elab::session::check_library(&project, lib, options).expect("a session");
        let leaves = line.leaves(false, false);
        let mut by_file: BTreeMap<&Path, &[Span]> = BTreeMap::new();
        let mut d = cst.decl(*d);
        let name = &project.libraries[lib].name;
        let options = antt_elab::session::CheckOptions {
        let registry = antt_terms::native::NativeRegistry::new(antt_native::ALL);
        let seen = seen(name, &checked);
        let start = src.find(leaf).expect("it stands in the text") as u32;
        let tag = tree.rsplit('/').next().expect("a folder's name");
        line: &UseDecl,
        lists: BTreeMap::new(),
        marked >= 5 && moved > 0,
        marked,
        match kept(line, &line.tree, &|t| text(t).to_string(), &gone) {
        match path.is_dir() {
        match tree {
        moved,
        Span {
        std::env::temp_dir().join(format!("antt-unused-oracle-{tag}-{}", std::process::id()));
        std::process::id()
        taken >= at_least,
        text: &dyn Fn(antt_elab::token::TokIx) -> String,
        tree: &UseTree,
        unused
        unused.iter().any(|unused| unused.start == at)
        unused: Vec::new(),
        verdicts: BTreeMap::new(),
        warned_unopened,
        warned_unopened: 0,
        while let Decl::Marked { inner, .. } = d {
        {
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
        })
        });
        };
    ) -> Option<String> {
    ));
    );
    );
    );
    );
    );
    );
    // (from the last line to the first, so that the places before a cut stand)
    // (from the last line to the first, so that the places before a mark stand)
    // (the premise, over all of them together)
    // (where every listed file is edited, or was in the leg before, none of them is taken from its file)
    /// `CheckOptions::session_wanted`
    /// as `-j` counts them
    /// by leg, but for the first: how many modules that run left unopened whose header is warned of something else than an unused leaf
    /// by leg, but for the first: how many modules the run with `session_wanted` false left unopened with such a list
    /// by leg, but for the first: how many modules were taken from their checked files with a list that is not empty
    /// by library and kernel item: its hashes and mentions; by library and definition: its number in the unfolding order
    /// by library and kernel item: its hashes and mentions; how it came in and what its check read
    /// by library and module: the places of the leaves that are called unused, and what else the header is warned of
    /// by library, module and declaration: its status and its steps
    /// how many modules were left unopened whose header is warned of something else than an unused leaf
    /// how many modules were taken from their checked files with a list that is not empty
    /// how many of a run's hashes, mentions and numbers the marks on every such line moved, in a run from nothing
    /// how many of those were left unopened
    /// in how many files a line was marked
    /// the cache's directory
    /// what a run over a cache shares with one from nothing. By library, module and declaration: its status and the words of its refusal
    ] {
    antt_terms::with_large_stack(move |stack| {
    assert!(
    assert!(
    assert!(
    assert!(
    believed: usize,
    believed: Vec<(&'static str, usize)>,
    believed_unopened: usize,
    believed_unopened: Vec<(&'static str, usize)>,
    decls: BTreeMap<String, String>,
    differs: Vec<String>,
    dir: &'a Path,
    fn kept(
    for d in &cst.file {
    for d in cst.file.iter().rev() {
    for entry in std::fs::read_dir(from).expect("a folder").flatten() {
    for leg in [
    for lib in own_libraries(root, &project) {
    for line in lines.into_iter().rev() {
    for tree in &trees {
    for tree in trees {
    for tree in trees {
    found
    found
    hashes: BTreeMap<String, String>,
    holds(
    holds("all", &trees, 20);
    items: BTreeMap<String, String>,
    let (taken, differs) = take_them_off(tag, trees);
    let (toks, cst) = antt_elab::parse_file(src, stack).expect("a text that was checked parses");
    let (toks, cst) = antt_elab::parse_file(src, stack).expect("a text that was checked parses");
    let _ = std::fs::remove_dir_all(&base);
    let _ = std::fs::remove_dir_all(&base);
    let _ = std::fs::remove_dir_all(&base);
    let _ = std::fs::remove_dir_all(&base);
    let at = |leaf: &str| {
    let base =
    let base = std::env::temp_dir().join(format!(
    let called_unused = |leaf: &antt_elab::cst::UseLeaf| {
    let found =
    let found = antt_terms::with_large_stack(move |stack| {
    let gone = |path| {
    let mut lines: Vec<&UseDecl> = Vec::new();
    let mut out = src.to_string();
    let mut out = src.to_string();
    let mut shot = Shot {
    let OverACache {
    let project = antt_elab::project::Project::read(&root.join(antt_elab::project::PROJECT_FILE))
    let root = antt_root();
    let root = antt_root();
    let src = "pub from Aa use xx, yy as zz\nuse Bb\nunfoldable from Cc use Dd.ee, Dd.ff, gg\nfrom Hh use ii,\n  jj\n\nt : Type 1\nt = Type 0\n";
    let text = |t| toks.text(src, t);
    let trees: Vec<&str> = trees.iter().map(String::as_str).collect();
    let trees: Vec<&str> = trees.iter().map(String::as_str).collect();
    let trees: Vec<(PathBuf, PathBuf)> = (trees.iter().enumerate())
    let trees: Vec<PathBuf> = trees.iter().map(|tree| base.join(tree)).collect();
    let trees: Vec<String> = (fixture_libraries().iter())
    let trees: Vec<String> = (fixture_libraries().iter())
    lists: BTreeMap<String, String>,
    marked: usize,
    moved: usize,
    out
    out
    println!(
    println!("UNUSED-ORACLE: {tag}: {taken} leaves taken off, and nothing differs");
    session_wanted: bool,
    shot
    std::fs::create_dir_all(to).expect("a folder");
    threads: usize,
    unused: Vec<(PathBuf, Vec<Span>)>,
    verdicts: BTreeMap<String, String>,
    warned_unopened: usize,
    warned_unopened: Vec<(&'static str, usize)>,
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
    } = over_a_cache("all", &trees);
    });
    });
    };
    };
    };
    };
#[derive(Clone, Copy)]
#[ignore = "minutes long, and of use only while lib and the ports hold unused leaves"]
#[path = "common/seen.rs"]
#[test]
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//!
//!
//!
//!
//!
//!
//! a step.
//! A tree is checked without a cache. Every leaf that the check calls unused is taken off, all at once, in a copy of the tree. The copy is
//! checked, and the two runs are compared, declaration by declaration and item by item. The second run is to call nothing unused.
//! each kernel item's hashes and mentions, and each definition's number in the unfolding order. In half of the states that run has two more
//! edited, then every other one, so that a module is taken from its file, list and all, while a module below or above it changes. Between two
//! edits the tree is as it was. In each
//! move with the header's lines. A module that was in the session only for a line that is gone: what the second run no longer holds.
//! NOT COMPARED: the words of goals and notes. How a name is printed goes by what the header brings, so they may write a name otherwise. Places, which
//! NOT COVERED: leaves one by one (all of a file's go at once).
//! not what an item mentions or what its check read (the numbers by which conversion chooses what to unfold first are among the reads), not
//! OVER A CACHE ([`over_a_cache`]). The line of a checked file that states the module's unused leaves counts for the module's
//! place in the unfolding order. So a tree goes through a row of states over ONE cache directory. The files that hold such leaves are edited in two
//! state the run over the cache is held to a run from nothing: in the leaves that are called unused, what else the header is warned of, each reported declaration's verdict,
//! tests/common/seen.rs sees, and each module's unused leaves and its header's other warnings are among that.
//! that `antt check DIR` sets. It leaves a file that holds unopened, and says of the module what the file's head says, the unused leaves among
//! that. It is held to the run from nothing in the same things, but that it need not hold an item: its session holds none of a module that
//! THE CONTRACT: a leaf that antt calls unused can be taken off its line, and nothing moves. Not a verdict, not a kernel item's content hash,
//! The oracle for `use` leaves that nothing uses.
//! threads, as `Cache::threads` is under `-j 3`; the run from nothing has one.
//! UNDER `-j`, besides: tests/walks_oracle.rs and tests/schedule_oracle.rs hold a run on threads to a run on one, in what
//! UNOPENED. In each state a second run goes over a copy of the cache as the state found it, with `CheckOptions::session_wanted` false, the flag
//! was left unopened (tests/incremental_oracle.rs holds that module by module).
//! ways: the leaves are taken off, or `pub` is written before each unmarked line that holds one, which makes the line count. First all of them are
/// `cache`: the cache to go over. `None`: a run from nothing, which asks for the session.
/// `PickUses` would then have another body with the line than without.
/// `src` with `pub` before each `use` line that has no mark and holds a leaf at one of `unused`. A leaf of a `pub` line counts as used.
/// `src` without the leaves of its `use` lines that stand at `unused` (`antt_elab::session::ModuleReport::unused`). A group that is left empty goes
/// Copies the folder `from` to `to`, which is not there.
/// How a run goes over a cache.
/// list a library of another tree. It gives how many leaves it took off, and what differed.
/// The fixture libraries over a cache. In `unfolding`, the mark on `PickF`'s line raises it over `PickQ`, and `PickUses` gets another body.
/// The fixture libraries, whose unused leaves stay as they are. In `unfolding`, `PickF` has a line that would raise it over `PickQ` if it counted, and
/// The library and the ports. Run by hand: once their unused leaves are gone there is nothing here to go by.
/// The oracle over `trees`, folders under antt's root, each with a project file. They are copied together, as they lie, since a project may
/// The oracle over a cache, over `trees` as in [`take_them_off`], each with a cache directory of its own.
/// What [`over_a_cache`] found.
/// What is compared of one run over the project at `root`, and the leaves that it called unused, by file.
/// with them, and so does a line. A line of which something stays is written anew on one line, and a comment that stood inside it is lost.
fn a_leaf_that_is_called_unused_can_go_in_lib_and_the_ports() {
fn a_leaf_that_is_called_unused_can_go_in_the_fixture_libraries() {
fn copy(from: &Path, to: &Path) {
fn holds(tag: &str, trees: &[&str], at_least: usize) {
fn marked_pub(src: &str, unused: &[Span], stack: antt_terms::StackBudget) -> String {
fn over_a_cache(tag: &str, trees: &[&str]) -> OverACache {
fn over_a_cache_the_unused_leaves_count_as_they_do_from_nothing() {
fn shot(root: &Path, stack: antt_terms::StackBudget, cache: Option<Over<'_>>) -> Shot {
fn take_them_off(tag: &str, trees: &[&str]) -> (usize, Vec<String>) {
fn the_leaves_are_taken_off_as_written() {
fn without(src: &str, unused: &[Span], stack: antt_terms::StackBudget) -> String {
mod common;
mod seen;
struct Over<'a> {
struct OverACache {
struct Shot {
use antt_elab::cst::{Decl, UseDecl, UseTree};
use antt_elab::span::Span;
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
