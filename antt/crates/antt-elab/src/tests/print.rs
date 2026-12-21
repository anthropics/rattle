// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Checks that the print of what was built ([`crate::print`]) reads back: a text is driven through an entry group by group, as a host's
//! would be, and what the entry printed is driven again.

use super::nm;
use crate::ast::{BinderKind, Derived, Fixity, GlobalId};
use crate::build::{
    ArgPat, Argument, Bind, Builder, Group, LamBind, Let, LetBind, Level, Lhs, Misuse, Node,
    OpHead, Pat, PatHead, TuplePattern, Var,
};
use crate::cst::Assoc;
use crate::fmt::FmtScope;
use crate::hash::Map;
use crate::names::{NameRef, NameTable};
use crate::plugin::{
    Bracket, BuiltModule, Filling, Plugin, PluginModule, Plugins, Refusal, Scope, WithPlugins,
};
use crate::print::{Place, PlaceId, Printed, Shown, Stands};
use crate::scope::{FileId, ResKind, Resolution};
use crate::session::entry::{Built, Entry, GuestScope, ImportLine, UseLine};
use crate::session::{
    Cache, CheckOptions, Child, MemoryModules, NoModules, Status, check_modules, print_modules,
};
use crate::span::Span;
use std::sync::Arc;

pub(super) use crate::print::comparable;

/// Every `.antt` file under `dirs`, which are given from antt's root.
pub(super) fn files(dirs: &[&str]) -> Vec<std::path::PathBuf> {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let (mut files, mut dirs): (Vec<_>, Vec<_>) =
        (Vec::new(), dirs.iter().map(|d| root.join(d)).collect());
    while let Some(d) = dirs.pop() {
        for e in std::fs::read_dir(&d).unwrap_or_else(|e| panic!("{}: {e}", d.display())) {
            let p = e.expect("entry").path();
            if p.is_dir() {
                dirs.push(p);
            } else if p.extension().is_some_and(|x| x == "antt") {
                files.push(p);
            }
        }
    }
    files.sort();
    files
}

/// The first line in which two texts differ, as each has it.
fn first_difference(a: &str, b: &str) -> String {
    let differ = a
        .lines()
        .zip(b.lines())
        .enumerate()
        .find(|(_, (a, b))| a != b);
    match differ {
        Some((k, (a, b))) => format!("line {}:\n  {a}\n  {b}", k + 1),
        None => format!(
            "one has {} lines, the other {}",
            a.lines().count(),
            b.lines().count()
        ),
    }
}

/// Checks the places of `print` against the resolution table that antt's scope checker made of its text: each says of the same uses that they
/// name what is bound or declared at the same place of the text. Left out on both sides: what is declared in another text.
fn places_agree(print: &Printed, resolved: &[Resolution]) -> Result<(), String> {
    type Pairs = std::collections::BTreeSet<((u32, u32), (u32, u32))>;
    let at = |p: &Place| (p.at.start, p.at.end);
    let declared = |item: &std::sync::Arc<str>| {
        (print.places.iter())
            .find(|p| matches!(&p.stands, Stands::Declared(Some(name)) if name == item))
            .map(at)
    };
    let mut said = Pairs::new();
    for p in &print.places {
        match &p.stands {
            Stands::Local(q) => _ = said.insert((at(p), at(&print.places[q.0 as usize]))),
            Stands::Global(g) => said.extend(declared(g).map(|site| (at(p), site))),
            Stands::OneOf(all) => {
                said.extend(all.iter().filter_map(|g| Some((at(p), declared(g)?))))
            }
            Stands::Declared(_)
            | Stands::Bound
            | Stands::Module(_)
            | Stands::Label
            | Stands::Written => {}
        }
    }
    let read: Pairs = (resolved.iter())
        .filter(|r| r.site.file == FileId(0) && r.occurrence != r.site.span)
        .filter(|r| !matches!(r.kind, ResKind::Hole | ResKind::Module))
        // (a name of a `where` block's `open` line leads to the line's list, where the print has a label)
        .filter(|r| {
            let there = (r.site.span.start, r.site.span.end);
            !(print.places.iter()).any(|p| at(p) == there && p.stands == Stands::Label)
        })
        .map(|r| {
            (
                (r.occurrence.start, r.occurrence.end),
                (r.site.span.start, r.site.span.end),
            )
        })
        .collect();
    // (the scope checker has no row for the name on a fixity line)
    let on_a_fixity_line = |from: u32| {
        let before = &print.text[..from as usize];
        let line = &before[before.rfind('\n').map_or(0, |n| n + 1)..];
        matches!(
            line.split_whitespace().next(),
            Some("infix" | "infixl" | "infixr")
        )
    };
    said.retain(|((from, _), _)| !on_a_fixity_line(*from));
    let text =
        |(from, to): (u32, u32)| format!("`{}` at {from}", &print.text[from as usize..to as usize]);
    let shown =
        |(use_, site): &((u32, u32), (u32, u32))| format!("{} for {}", text(*use_), text(*site));
    let only_said: Vec<_> = said.difference(&read).take(3).map(shown).collect();
    let only_read: Vec<_> = read.difference(&said).take(3).map(shown).collect();
    match only_said.is_empty() && only_read.is_empty() {
        true => Ok(()),
        false => Err(format!(
            "only the places say {only_said:?}; only the scope checker says {only_read:?}"
        )),
    }
}

/// What is wrong with a print: in a word, and at length.
type Wrong = (String, String);

/// Checks that the print in `first`, which came of driving the text at `path`, reads back. `same_trees`: also to the trees that were printed.
fn reads_back(
    path: &std::path::Path,
    first: &super::entry::Driven,
    same_trees: bool,
    stack: antt_terms::StackBudget,
    cache: Option<&std::path::Path>,
) -> Result<(), (&'static str, String)> {
    let (print, trees) = (&first.print, &first.trees);
    let Some(second) = super::entry::printed(path, &print.text, stack, cache, false) else {
        let why = match crate::parse_file(&print.text, stack) {
            Err(e) => e.render(&print.text),
            Ok(_) => "it parses".to_string(),
        };
        return Err(("the print cannot be driven", why));
    };
    let names =
        |trees: &[super::entry::Tree]| trees.iter().map(|t| t.name.clone()).collect::<Vec<_>>();
    if names(trees) != names(&second.trees) {
        let (was, is) = (names(trees), names(&second.trees));
        let gone: Vec<_> = was.iter().filter(|n| !is.contains(n)).collect();
        let new: Vec<_> = is.iter().filter(|n| !was.contains(n)).collect();
        return Err((
            "other groups",
            format!("gone: {gone:?}; new: {new:?}\n{}", print.text),
        ));
    }
    // (A group that holds a nested action is held to its likeness. The maker of the action's variable is given with the action's words as they were written, and a
    // print drops a bracket that is not needed. And where the block must be written as a chain of `◌>>=◌`, the print writes the variable's binder.)
    // (So is one with an `open` line in a `where` block or a record's body: the print writes the projections, whose tokens hold a dot.)
    let same = |a: &super::entry::Tree, b: &super::entry::Tree| {
        a.tree == b.tree || (a.by_likeness && a.likeness.is_some() && a.likeness == b.likeness)
    };
    let other = (trees.iter().zip(&second.trees)).find(|(a, b)| !same(a, b));
    if let (true, Some((a, _))) = (same_trees, other) {
        return Err(("another tree", format!("`{}` in\n{}", a.name, print.text)));
    }
    if first.statuses != second.statuses {
        return Err(("other verdicts", print.text.clone()));
    }
    // (Less the comment above the print's own `use` lines. Read as a text, those lines are stated ones, so the second print has them with no comment, and only the rest is compared.)
    let stated = print.text.replace(OWN, "");
    if second.print.text != stated {
        return Err((
            "the print's print is another",
            first_difference(&stated, &second.print.text),
        ));
    }
    if let Err(said) = places_agree(print, &second.resolved) {
        return Err(("the places are not the scope checker's", said));
    }
    // (the print reads back: so the net has nothing to say of it)
    if !print.read_otherwise.is_empty() {
        let said = format!("{:?}\n{}", print.read_otherwise, print.text);
        return Err(("the net gives a false alarm", said));
    }
    let brought = crate::session::operators::of_file(path, &print.text, Default::default(), stack);
    let brought = brought.map_err(|why| ("`antt fmt` refuses it", why))?;
    let (plugins, width) = (Default::default(), Some(crate::fmt::WIDTH));
    let laid_out = crate::parse_file(&print.text, stack).and_then(|(toks, cst)| {
        let text = (&*print.text, &toks, &cst);
        crate::fmt::with_its_lines_broken(text, stack, &plugins, &brought, width)
    });
    match laid_out {
        Ok(formatted) if formatted.trim_end() == print.text.trim_end() => Ok(()),
        Ok(formatted) => Err((
            "`antt fmt` lays it out otherwise",
            first_difference(&print.text, &formatted),
        )),
        Err(e) => Err(("`antt fmt` refuses it", format!("{e:?}"))),
    }
}

fn lines_broken_anew(print: &str) -> String {
    let stack = antt_terms::StackBudget::UNLIMITED;
    let (toks, cst) = crate::parse_file(print, stack).expect("it parses");
    let (text, plugins) = ((print, &toks, &cst), Default::default());
    crate::fmt::with_its_lines_broken(text, stack, &plugins, &[], None).expect("it is laid out")
}

/// Checks what each recorded type of a text that was driven says that it is about ([`crate::elab::About`]): a node or a name of a numbered
/// arena. A node as a whole, and a name's token, is recorded at the same place each time. There is one exception: a probe is run
/// once more with its contents in its stead ([`crate::ast::Ast::take_probes`]), and in that run its node stands at the contents' place.
/// Only a formula has no more than its place.
fn records_say_what_they_are_about(recorded: &[crate::elab::Info]) -> Result<(), String> {
    use crate::elab::About;
    let mut whole: crate::hash::Map<About, Span> = Default::default();
    for i in recorded {
        match i.about {
            About::Node(0, _) | About::Head(0, _) => {
                return Err(format!("in an arena with no number: {i:?}"));
            }
            About::Node(..) | About::Name(_) => {
                let at = *whole.entry(i.about).or_insert(i.span);
                if !(at.covers(i.span) || i.span.covers(at)) {
                    return Err(format!("recorded at {at:?} before: {i:?}"));
                }
            }
            // (an operator's parts stand at several places)
            About::Head(..) => {}
            About::Place if i.ty == "𝔽" => {}
            About::Place => return Err(format!("about nothing: {i:?}")),
        }
    }
    Ok(())
}

/// Checks the types that were laid over `print` by what each record is about against what the records say by their spans, which is how an
/// editor lays them over a text. `src` is the text that was driven. There a name's place in the tree is its own, so wherever one thing
/// alone was recorded at a span the two must agree: so each record names the right node. `all_is_elaborated`: every declaration was
/// admitted or is an axiom, and no note says that text in a dead position was passed over. Only such a text is held to having a type at each binder:
/// a declaration that is refused stops part-way. Returns how many places were compared.
fn types_agree(
    src: &str,
    print: &Printed,
    recorded: &[crate::elab::Info],
    all_is_elaborated: bool,
) -> Result<usize, String> {
    use crate::elab::{About, InfoKind, Run};
    // (a name that is a node by itself is one thing)
    let thing = |about: About| match about {
        About::Head(tree, node) => About::Node(tree, node),
        other => other,
    };
    let mut at: crate::hash::Map<Span, Option<About>> = Default::default();
    let mut nodes: crate::hash::Map<Span, Vec<(Option<Run>, &str)>> = Default::default();
    let mut names: crate::hash::Map<Span, Vec<&str>> = Default::default();
    let mut at_their_use: crate::hash::Map<Span, Vec<&str>> = Default::default();
    for i in recorded {
        // (A tactic's account of its call is recorded as a node's type is, at the tactic's name. Where the call is that name alone, `cc`, it is a second thing at the call's span.)
        let about = match (i.kind, i.about) {
            (InfoKind::Checked | InfoKind::Synthesized, About::Head(..)) => i.about,
            _ => thing(i.about),
        };
        let one = at.entry(i.span).or_insert(Some(about));
        if *one != Some(about) {
            *one = None;
        }
        match i.kind {
            InfoKind::Checked | InfoKind::Synthesized => {
                i.add_reading(nodes.entry(i.span).or_default(), &i.ty);
            }
            InfoKind::Name | InfoKind::HeadAtItsUse => {
                let readings = match i.kind {
                    InfoKind::Name => &mut names,
                    _ => &mut at_their_use,
                };
                let readings = readings.entry(i.span).or_default();
                if !readings.contains(&i.ty.as_str()) {
                    readings.push(&i.ty);
                }
            }
            _ => {}
        }
    }
    let as_written = crate::ide::binders_shown_as_written(src);
    let trees_recorded: std::collections::BTreeSet<u32> = (recorded.iter())
        .filter_map(|i| match i.about {
            About::Node(tree, _) | About::Head(tree, _) => Some(tree),
            _ => None,
        })
        .collect();
    let (mut compared, mut untyped) = (0, Vec::new());
    for (k, p) in print.places.iter().enumerate() {
        // (the printer names an item as the session's tables do when it is over: else the item is not found, and has no color)
        if let (Stands::Global(name) | Stands::Declared(Some(name)), None) = (&p.stands, p.kind) {
            return Err(format!("`{name}` is no item's whole name"));
        }
        // (every name has a color, wherever what it stands for is declared; the bytes of a refused node have none)
        if p.kind.is_none() && p.stands != Stands::Written {
            let name = &print.text[p.at.start as usize..p.at.end as usize];
            return Err(format!("`{name}` ({:?}) has no color", p.stands));
        }
        let laid = print.types.iter().find(|t| t.place == PlaceId(k as u32));
        // (A binder that an editor shows by what the text writes at it has its type recorded in a tree that is printed: unless nothing
        // at all was recorded of its tree, as of a declaration that was not elaborated, or was elaborated again without recording.
        // Its tree is taken to be that of the next name that has one: a binder stands before its scope.)
        let tree_of = |q: &Place| match q.about {
            Some(About::Node(tree, _) | About::Head(tree, _)) => Some(tree),
            _ => None,
        };
        let its_tree = print.places[k..].iter().find_map(tree_of);
        if p.stands == Stands::Bound
            && as_written.contains(&p.from)
            && laid.and_then(|t| t.here).is_none()
            && its_tree.is_none_or(|tree| trees_recorded.contains(&tree))
        {
            let name = &print.text[p.at.start as usize..p.at.end as usize];
            let line_from = print.text[..p.at.start as usize]
                .rfind('\n')
                .map_or(0, |at| at + 1);
            let line = print.text[line_from..].lines().next().unwrap_or("");
            untyped.push(format!("`{name}` in the line: {line}"));
        }
        // (A label's type is another node's. A level's name, or a dimension's in a formula, has the span of the node around it, whose type
        // is not the name's. A formula that is one variable is recorded by its place alone.)
        let name = &print.text[p.at.start as usize..p.at.end as usize];
        if p.stands == Stands::Label
            || p.from.text(src) != name
            || !matches!(at.get(&p.from), Some(Some(one)) if *one != About::Place)
        {
            continue;
        }
        // (what says that a text is cut is kept beside it)
        let uncut = |ty: &str| {
            ty.trim_end_matches(antt_text::print::CUT_MARKER)
                .to_string()
        };
        let of_the_node = nodes.get(&p.from).map(|all| {
            let first = |(k, (_, ty)): &(usize, &(_, &str))| all[..*k].iter().all(|it| it.1 != *ty);
            Vec::from_iter(all.iter().enumerate().filter(first).map(|(_, it)| it.1))
        });
        let of_the_name = || at_their_use.get(&p.from).or_else(|| names.get(&p.from));
        let by_span = (of_the_node.as_ref().or_else(of_the_name)).map(|all| match all[..] {
            [one] => uncut(one),
            _ => all.join(" ∣ "),
        });
        let by_what_it_is = laid
            .and_then(|t| t.here)
            .map(|no| print.shown[no as usize].text.clone());
        if by_span != by_what_it_is {
            return Err(format!(
                "at `{name}` ({:?}, {:?}): {by_span:?} by its span, {by_what_it_is:?} by what it is",
                p.at, p.about
            ));
        }
        compared += 1;
    }
    if !untyped.is_empty() && all_is_elaborated {
        return Err(format!("binders with no type: {}", untyped.join(" ;; ")));
    }
    Ok(compared)
}

/// Checks that the print of the text at `path` reads back, and then the print of the same groups built with generated binders in
/// the place of written ones, whose names may come out primed. `Ok(None)`: the text cannot be driven. Else: at how many of the
/// print's places the types were compared ([`types_agree`]), and how many it has.
pub(super) fn held(
    path: &std::path::Path,
    stack: antt_terms::StackBudget,
    cache: Option<&std::path::Path>,
) -> Result<Option<[usize; 2]>, Wrong> {
    let src = std::fs::read_to_string(path).expect("readable");
    let Some(first) = super::entry::printed(path, &src, stack, cache, false) else {
        return Ok(None);
    };
    // (a check admits the ports whole, so what is refused of them here is the driver's doing)
    let refused = |it: &(String, Status)| !matches!(it.1, Status::Admitted | Status::Axiom);
    let ports = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../port");
    if path.starts_with(ports) && first.statuses.iter().any(refused) {
        let said = format!("{:?}", first.errors);
        return Err(("the text is refused as it is driven".to_string(), said));
    }
    reads_back(path, &first, true, stack, cache)
        .map_err(|(what, said)| (what.to_string(), said))?;
    records_say_what_they_are_about(&first.recorded).map_err(|said| {
        (
            "a recorded type does not say what it is about".to_string(),
            said,
        )
    })?;
    let all_is_elaborated = !first.passes_over
        && (first.statuses.iter())
            .all(|(_, status)| matches!(status, Status::Admitted | Status::Axiom));
    let compared =
        types_agree(&src, &first.print, &first.recorded, all_is_elaborated).map_err(|said| {
            (
                "a type is laid at another place than its span says".to_string(),
                said,
            )
        })?;
    // (the driver numbers the name that an `open` generates as the scope checker does, which a twin's own names would upset)
    if !first.trees.iter().any(|t| t.opens_a_term) {
        let twin = super::entry::printed(path, &src, stack, cache, true).expect("it was driven");
        // (The print must get the twin's own verdicts: a tactic reaches a generated binder as it reaches the name that the print gives it.)
        // (Of a form that a built body shows, the net cannot tell whether it is a strict field.)
        let mut said = twin.print.read_otherwise.iter();
        if !said.any(|it| it.1.contains("an `unfold … in` opens")) {
            reads_back(path, &twin, false, stack, cache)
                .map_err(|(what, said)| (format!("with generated binders: {what}"), said))?;
        }
    }
    Ok(Some([compared, first.print.places.len()]))
}

/// Checks that the print of each of `all` reads back: at most 16 at a time, or with a cache one after another, so that each finds its
/// imports checked by those before it. Returns how many were driven. At half the places of them all or more, the types that were laid
/// over the print have been held to what the records' spans say. (The others have no type of their own: what is declared, a label, a
/// level's name, a module's.)
fn all_read_back(all: &[std::path::PathBuf], cache: Option<&std::path::Path>) -> usize {
    let next = std::sync::atomic::AtomicUsize::new(0);
    let found = std::sync::Mutex::new((0usize, Vec::new()));
    let places = std::sync::Mutex::new([0usize; 2]);
    let workers = match cache {
        Some(_) => 1,
        None => std::thread::available_parallelism().map_or(4, |n| n.get().min(16)),
    };
    std::thread::scope(|scope| {
        for _ in 0..workers {
            scope.spawn(|| {
                while let Some(path) =
                    all.get(next.fetch_add(1, std::sync::atomic::Ordering::Relaxed))
                {
                    let (p, dir) = (path.clone(), cache.map(std::path::Path::to_path_buf));
                    let held =
                        antt_terms::with_large_stack(move |stack| held(&p, stack, dir.as_deref()));
                    let mut found = found.lock().unwrap();
                    match held {
                        Ok(driven) => {
                            found.0 += usize::from(driven.is_some());
                            let mut places = places.lock().unwrap();
                            let [compared, all] = driven.unwrap_or_default();
                            *places = [places[0] + compared, places[1] + all];
                        }
                        Err((what, said)) => found.1.push((what, path.display().to_string(), said)),
                    }
                }
            });
        }
    });
    let (driven, mut wrong) = found.into_inner().unwrap();
    wrong.sort();
    // (how many of each kind, which texts, and the beginning of what is said of each)
    let mut said = String::new();
    for kind in wrong.chunk_by(|a, b| a.0 == b.0) {
        let paths: Vec<&str> = (kind.iter())
            .map(|(_, path, _)| path.rsplit("/../../").next().unwrap_or(path))
            .collect();
        said += &format!("\n== {}: {}\n{paths:#?}\n", kind[0].0, kind.len());
        for (_, _, at_length) in kind {
            let short: String = at_length.chars().take(240).collect();
            said += &format!("-- {}\n", short.replace('\n', " / "));
        }
    }
    assert!(
        wrong.is_empty(),
        "{} prints are wrong, {driven} are right:{said}",
        wrong.len()
    );
    let [compared, places] = places.into_inner().unwrap();
    assert!(
        compared * 2 >= places,
        "the types were compared at {compared} of {places} places"
    );
    driven
}

/// The accepted fixtures and antt's own library read back from their prints.
#[test]
fn the_prints_of_the_accepted_fixtures_and_the_library_read_back() {
    let all = files(&["fixtures/surface/accept", "lib/src"]);
    let driven = all_read_back(&all, None);
    assert_eq!(driven, all.len(), "every one of them can be driven");
}

/// The same over the three ported libraries, which import one another deeply: so the runs share a cache directory.
#[test]
#[ignore = "long: run by name when print.rs or the scoped tree changes"]
fn the_prints_of_the_ported_libraries_read_back() {
    let mut all = files(&[
        "port/cubical/src",
        "port/collections/src",
        "port/seplogic/src",
    ]);
    // (A text of `mod` and `use` lines alone declares nothing, so it has no group to print. The driver cannot open such a text where a
    // line names a module that two of its globs bring.)
    all.retain(|path| {
        let text = std::fs::read_to_string(path).expect("readable");
        text.lines().any(|line| {
            let first = (line.split_whitespace()).find(|w| !matches!(*w, "pub" | "unfoldable"));
            first.is_some_and(|w| {
                (!matches!(w, "mod" | "use" | "from") || line.starts_with("mod _"))
                    && !w.starts_with("--")
            })
        })
    });
    let dir = std::env::temp_dir().join(format!("antt-prints-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let driven = all_read_back(&all, Some(&dir));
    let _ = std::fs::remove_dir_all(&dir);
    assert_eq!(driven, all.len(), "every module of the ports can be driven");
}

/// For whoever works on the printer: the print of the text at the path in `ANTT_PRINT_OF`, given from antt's root, what is wrong with
/// it, and its places from the byte in `ANTT_PRINT_FROM` on. Under `ANTT_PRINT_TWIN`: of the same groups built with generated binders.
#[test]
#[ignore = "a tool: it shows the print of one text"]
fn show_a_print() {
    let Ok(path) = std::env::var("ANTT_PRINT_OF") else {
        return;
    };
    let from: u32 =
        std::env::var("ANTT_PRINT_FROM").map_or(u32::MAX, |n| n.parse().expect("a number"));
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .join(path);
    antt_terms::with_large_stack(move |stack| {
        let src = std::fs::read_to_string(&path).expect("readable");
        let twin = std::env::var("ANTT_PRINT_TWIN").is_ok();
        let Some(first) = super::entry::printed(&path, &src, stack, None, twin) else {
            return println!("it cannot be driven");
        };
        println!("{}", first.print.text);
        println!("ERRORS {:#?}", first.errors);
        for p in first
            .print
            .places
            .iter()
            .filter(|p| p.at.start >= from)
            .take(40)
        {
            println!(
                "{:?} {:?} {:?}",
                p.at,
                &first.print.text[p.at.start as usize..p.at.end as usize],
                p.stands
            );
        }
        println!(
            "{:?}",
            held(&path, stack, None).map_err(|(what, said)| format!("{what}: {said:.600}"))
        );
    });
}

/// A test's host over a text, which may be empty. What it builds itself it places at [`AT`].
struct Host {
    entry: Entry<'static>,
    names: NameTable<'static, 'static>,
    b: Builder<'static>,
}

const BY: &str = "this test";
const AT: Span = Span { start: 0, end: 0 };

impl Host {
    fn over(text: &'static str) -> Host {
        let opts = CheckOptions::on(antt_terms::StackBudget::UNLIMITED);
        let mut entry = Entry::open("Main", &[], &mut NoModules, opts).expect("opens");
        entry.prints();
        Host {
            b: entry.builder(),
            names: NameTable::unbranded(text),
            entry,
        }
    }

    /// `name : ty`, `name = body`; under a generated name if `generated`. Returns its id.
    fn define(
        &mut self,
        name: (&str, bool),
        parts: impl FnOnce(&mut Host, &mut Group<'static>) -> (Node, Node),
    ) -> GlobalId {
        self.define_under(&[], name, parts)
    }

    /// [`Host::define`] in these `mod _` blocks, outermost first.
    fn define_under(
        &mut self,
        blocks: &[&crate::build::Module<'static>],
        (name, generated): (&str, bool),
        parts: impl FnOnce(&mut Host, &mut Group<'static>) -> (Node, Node),
    ) -> GlobalId {
        let mut g = self.b.group(&[], blocks);
        let (ty, body) = parts(self, &mut g);
        g.clause(Lhs::Alias, body, Vec::new(), AT);
        let built = match generated {
            true => g.function(self.names.generated(&nm(name), BY, AT).expect("a hint"), ty),
            false => g.function(self.names.given(&nm(name), BY, AT).expect("a name"), ty),
        };
        let out = self.entry.submit(&self.names, &built.expect("closes"));
        assert!(out.refused.is_none(), "{:?}", out.refused);
        let statuses: Vec<_> = out
            .reports
            .iter()
            .map(|d| (&d.name, d.status, &d.errors))
            .collect();
        assert!(
            out.reports.iter().all(|d| d.status == Status::Admitted),
            "{statuses:?}"
        );
        (out.minted.first().map(|(_, g)| *g)).unwrap_or_else(|| out.generated[0].1)
    }

    /// The print, which has been read back as a text and found to have as many declarations, all admitted.
    fn printed(mut self) -> Printed {
        let print = self.entry.printed();
        let fin = self.entry.finish(&self.names);
        let stack = antt_terms::StackBudget::UNLIMITED;
        let read = super::entry::printed(
            std::path::Path::new("Main.antt"),
            &print.text,
            stack,
            None,
            false,
        );
        let read = read.unwrap_or_else(|| panic!("it does not read back:\n{}", print.text));
        assert_eq!(
            read.statuses.len(),
            fin.report.decls.len(),
            "{}",
            print.text
        );
        let admitted = read.statuses.iter().all(|(_, s)| *s == Status::Admitted);
        assert!(
            admitted,
            "{:?}\n{:?}\n{}",
            read.statuses, read.errors, print.text
        );
        assert_eq!(print.read_otherwise, Vec::new(), "{}", print.text);
        print
    }
}

fn arrow(g: &mut Group<'static>, dom: Node, cod: Node) -> Node {
    let dom = Bind::Domain {
        kind: BinderKind::Explicit,
        ty: dom,
        marker: AT,
    };
    g.pi(vec![dom], cod, AT)
}

/// Each arena of an entry has a number of its own, and none has 0, however many builders the entry hands out: what is recorded of a node is
/// found again by its arena's number and its own ([`crate::elab::About`]), and so is what one reading of a clause carries to the next.
#[test]
fn the_arenas_of_an_entry_are_numbered_apart() {
    let mut h = Host::over("");
    let mut seen = std::collections::BTreeSet::new();
    for _ in 0..300 {
        let mut b = h.entry.builder();
        for _ in 0..2 {
            let mut g = b.group(&[], &[]);
            let (ty, body) = (g.universe(Level::num(1), AT), g.universe(Level::num(0), AT));
            g.clause(Lhs::Alias, body, Vec::new(), AT);
            let name = h.names.generated(&nm("x"), BY, AT).expect("a hint");
            let tree = g.function(name, ty).expect("closes").scoped().ast.tree();
            assert!(
                tree != 0 && seen.insert(tree),
                "{tree} is 0, or is given twice"
            );
        }
    }
}

/// What a host can build and no text can write as it stands is respelled, so that the print reads back: a use that a nearer binder
/// of its spelling hides, a generated binder whose hint is in view, and a declaration under a generated name.
#[test]
fn what_no_text_could_write_is_respelled() {
    let mut h = Host::over("");
    let t = h.define(("T", false), |_, g| {
        (g.universe(Level::num(1), AT), g.universe(Level::num(0), AT))
    });
    let binary = |g: &mut Group<'static>| {
        let (a, b, c) = (g.global(t, AT), g.global(t, AT), g.global(t, AT));
        let cod = arrow(g, b, c);
        arrow(g, a, cod)
    };
    // two given binders of one spelling, and a use of the outer one under the inner
    h.define(("first", false), |h, g| {
        let outer = Var::given(&mut h.names, &nm("x"), BY, AT).expect("a name");
        let inner = Var::given(&mut h.names, &nm("x"), BY, AT).expect("a name");
        let body = g.local(outer, AT);
        let body = g.lam(vec![LamBind::Name(outer), LamBind::Name(inner)], body, AT);
        (binary(g), body)
    });
    // two generated binders of one hint
    h.define(("second", false), |h, g| {
        let outer = Var::generated(&mut h.names, &nm("x"), BY, AT).expect("a hint");
        let inner = Var::generated(&mut h.names, &nm("x"), BY, AT).expect("a hint");
        let body = g.local(inner, AT);
        let body = g.lam(vec![LamBind::Name(outer), LamBind::Name(inner)], body, AT);
        (binary(g), body)
    });
    // a declaration under a generated name whose hint the module has, and a use of it
    let helper = h.define(("first", true), |_, g| {
        (g.universe(Level::num(1), AT), g.global(t, AT))
    });
    h.define(("uses", false), |_, g| {
        (g.universe(Level::num(1), AT), g.global(helper, AT))
    });
    let print = h.printed();
    for line in [
        "first = λ x x'. x\n",
        "second = λ x x'. x'\n",
        "first' = T\n",
        "uses = first'\n",
    ] {
        assert!(print.text.contains(line), "no {line:?} in\n{}", print.text);
    }
    // the use of the helper leads to where the print declares it
    let text = |p: &Place| &print.text[p.at.start as usize..p.at.end as usize];
    let helper: std::sync::Arc<str> = "Main.first.@generated".into();
    let uses: Vec<_> = (print.places.iter())
        .filter(|p| p.stands == Stands::Global(helper.clone()))
        .collect();
    let declares =
        (print.places.iter()).filter(|p| p.stands == Stands::Declared(Some(helper.clone())));
    assert_eq!(uses.iter().map(|p| text(p)).collect::<Vec<_>>(), ["first'"]);
    assert_eq!(declares.map(text).collect::<Vec<_>>(), ["first'"]);
}

/// An item of a block that a host means as other modules see it ([`Group::global_from_outside`]) is written by its module's whole path, with the block's
/// parameters for arguments. A file's text reads that path so, and the print of a built module is such a text.
#[test]
fn an_item_that_is_meant_from_outside_its_block_is_written_by_the_whole_path() {
    let mut h = Host::over("zero");
    // `T : Type 1`, `T = Type 0`
    let t = h.define(("T", false), |_, g| {
        (g.universe(Level::num(1), AT), g.universe(Level::num(0), AT))
    });
    // `mod _ (B : Type 1) where`
    let mut header = h.b.module_group(&[]);
    let b = Var::given(&mut h.names, &nm("B"), BY, AT).expect("a name");
    let param = Bind::Named {
        name: b,
        kind: BinderKind::Explicit,
        ty: header.universe(Level::num(1), AT),
    };
    let block = header.module_header(vec![param], AT).expect("closes");
    // `keep : Type 1`, `keep = B`; and, at another parameter than the block's, `other : Type 1`, `other = Main.keep T`
    let keep = h.define_under(&[&block], ("keep", false), |_, g| {
        (g.universe(Level::num(1), AT), g.local(b, AT))
    });
    h.define_under(&[&block], ("other", false), |_, g| {
        let (f, a) = (g.global_from_outside(keep, AT), g.global(t, AT));
        let body = g.app(f, Argument::Explicit(a), AT);
        (g.universe(Level::num(1), AT), body)
    });
    // `data N : Type 0 where zero : N`; and a definition derived for it, at another parameter than the block's ([`Group::derived_from_outside`])
    let mut g = h.b.group(&[], &[&block]);
    let [n, zero] = ["N", "zero"].map(|name| h.names.given(&nm(name), BY, AT).expect("a name"));
    let own = g.sibling(n, AT);
    g.constructor_decl(&[zero], own);
    let ty = g.universe(Level::num(0), AT);
    let data = g.data(n, Vec::new(), ty).expect("closes");
    let [n, zero] = [0, 1].map({
        let minted = h.entry.submit(&h.names, &data).minted;
        move |k| minted[k].1
    });
    // `there : Main.N T`, `there = Main.zero`
    h.define_under(&[&block], ("there", false), |_, g| {
        let (f, a) = (g.global_from_outside(n, AT), g.global(t, AT));
        (
            g.app(f, Argument::Explicit(a), AT),
            g.constructor_ref(vec![zero], AT),
        )
    });
    // (the name that an author writes has the block's parameter, as in a text)
    h.define_under(&[&block], ("here", false), |h, g| {
        let scope = crate::session::entry::GuestScope {
            globals: vec![crate::scope::Import::lent(&nm("zero"), zero, None)],
            ..Default::default()
        };
        let value = (h.entry).term(&mut h.names, g, Span::new(0, 4), &scope);
        let parts = Let {
            pat: LetBind::Name(Var::given(&mut h.names, &nm("c"), BY, AT).expect("a name")),
            ty: None,
            value: value.expect("it reads"),
            body: g.global(t, AT),
        };
        (g.universe(Level::num(1), AT), g.let_(parts, AT))
    });
    h.define_under(&[&block], ("derived", false), |h, g| {
        let f = g.derived_from_outside(n, Derived::NoConfusion, AT);
        let f = g.app(f, Argument::Levels(vec![Level::num(0)]), AT);
        let a = g.global(t, AT);
        let parts = Let {
            pat: LetBind::Name(Var::given(&mut h.names, &nm("c"), BY, AT).expect("a name")),
            ty: None,
            value: g.app(f, Argument::Explicit(a), AT),
            body: g.global(t, AT),
        };
        (g.universe(Level::num(1), AT), g.let_(parts, AT))
    });
    // `data M : Type 0 where zero : M`, and its constructor alone
    let mut g = h.b.group(&[], &[&block]);
    let [m, its] = ["M", "zero"].map(|name| h.names.given(&nm(name), BY, AT).expect("a name"));
    let own = g.sibling(m, AT);
    g.constructor_decl(&[its], own);
    let ty = g.universe(Level::num(0), AT);
    let data = g.data(m, Vec::new(), ty).expect("closes");
    let minted = h.entry.submit(&h.names, &data).minted;
    h.define_under(&[&block], ("shares", false), |_, g| {
        (
            g.global(minted[0].1, AT),
            g.constructor_ref(vec![minted[1].1], AT),
        )
    });
    let text = h.entry.printed().text;
    assert!(text.contains("shares = Main.M.zero\n"), "{text}");
    assert!(text.contains("other = Main.keep T\n"), "{text}");
    assert!(text.contains("there = Main.zero\n"), "{text}");
    assert!(text.contains("here = let c = zero in T\n"), "{text}");
    assert!(
        text.contains("derived = let c = Main.N.NoConfusion {0} T in T\n"),
        "{text}"
    );
    let read = text.clone();
    let refused = antt_terms::with_large_stack(move |stack| {
        let mut none = MemoryModules(Map::default());
        let c = crate::session::check_with(&read, "Main", &mut none, CheckOptions::on(stack));
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        (c.decls.iter())
            .filter(|d| d.status != Status::Admitted)
            .map(|d| format!("{}: {:?}", d.name, d.errors))
            .collect::<Vec<String>>()
    });
    assert!(refused.is_empty(), "{text}\n{refused:?}");
}

/// A section has no whole path. So where a host builds one of a constructor inside its block, the print says that it may not read back.
#[test]
fn a_built_section_of_a_blocks_constructor_has_a_line() {
    let mut h = Host::over("");
    let (mut header, kind) = (h.b.module_group(&[]), BinderKind::Explicit);
    let [a, x, y, z] =
        ["A", "x", "y", "z"].map(|n| Var::given(&mut h.names, &nm(n), BY, AT).expect("a name"));
    let ty = header.universe(Level::num(0), AT);
    let block = header.module_header(vec![Bind::Named { name: a, kind, ty }], AT);
    let block = block.expect("closes");
    let mut g = h.b.group(&[], &[&block]);
    let [d, c, op] = ["D", "c", "◌∷◌"].map(|n| h.names.given(&nm(n), BY, AT).expect("a name"));
    let (assoc, level) = (crate::cst::Assoc::Right, 5);
    g.fixity(op, crate::ast::Fixity { assoc, level });
    let end = g.sibling(d, AT);
    g.constructor_decl(&[c], end);
    let fields = [x, y].map(|name| Bind::Named {
        name,
        kind,
        ty: g.sibling(d, AT),
    });
    let end = g.sibling(d, AT);
    let ty = g.pi(fields.into(), end, AT);
    g.constructor_decl(&[op], ty);
    let ty = g.universe(Level::num(0), AT);
    let data = g.data(d, Vec::new(), ty).expect("closes");
    let minted = h.entry.submit(&h.names, &data).minted;
    let [d, c, op] = [0, 1, 2].map(|k| minted[k].1);
    h.define_under(&[&block], ("t", false), |_, g| {
        let (ty, cod) = (g.global(d, AT), g.global(d, AT));
        let ty = g.pi(vec![Bind::Named { name: z, kind, ty }], cod, AT);
        let first = g.constructor_ref(vec![c], AT);
        (
            ty,
            g.op_app(OpHead::Con(vec![op]), vec![AT], vec![Some(first), None], AT),
        )
    });
    let print = h.entry.printed();
    let said =
        "  -- `◌∷◌` was built apart from its `mod _` block, and stands here by its bare name";
    assert!(
        print.incomplete && print.text.contains(said),
        "{}",
        print.text
    );
}

/// In a tree that is printed while its types are recorded, each kind of binder that has a written type is recorded: a block's
/// parameter, a component of a product, a λ's binder and a `let`'s.
#[test]
fn binders_with_a_written_type_are_recorded_in_a_tree_that_is_printed() {
    use crate::elab::About;
    let mut h = Host::over("");
    h.entry.records();
    let given =
        |h: &mut Host, name: &str| Var::given(&mut h.names, &nm(name), BY, AT).expect("a name");
    let named = |name, ty| Bind::Named {
        name,
        kind: BinderKind::Explicit,
        ty,
    };
    // `mod _ (B : Type 0) where`
    let mut header = h.b.module_group(&[]);
    let (b, ty) = (given(&mut h, "B"), header.universe(Level::num(0), AT));
    let block = header
        .module_header(vec![named(b, ty)], AT)
        .expect("closes");
    type Parts<'p> = &'p dyn Fn(&mut Host, &mut Group<'static>) -> (Node, Node);
    let submit = |h: &mut Host, name: &str, parts: Parts<'_>| {
        let mut g = h.b.group(&[], &[&block]);
        let (ty, body) = parts(h, &mut g);
        g.clause(Lhs::Alias, body, Vec::new(), AT);
        let name = h.names.given(&nm(name), BY, AT).expect("a name");
        let out = h
            .entry
            .submit(&h.names, &g.function(name, ty).expect("closes"));
        let admitted = out.reports.iter().all(|d| d.status == Status::Admitted);
        assert!(out.refused.is_none() && admitted, "{:?}", out.refused);
    };
    // `pair : Type 2`, `pair = (s : Type 1) × B`
    submit(&mut h, "pair", &|h, g| {
        let (s, of_s, last) = (given(h, "s"), g.universe(Level::num(1), AT), g.local(b, AT));
        let last = Bind::Domain {
            kind: BinderKind::Explicit,
            ty: last,
            marker: AT,
        };
        let pair = g.times(vec![named(s, of_s), last], AT);
        (g.universe(Level::num(2), AT), pair)
    });
    // `same : Type 2 → Type 2`, `same = λ (x : Type 2). let y : Type 2 = x in y`
    submit(&mut h, "same", &|h, g| {
        let (dom, cod) = (g.universe(Level::num(2), AT), g.universe(Level::num(2), AT));
        let ty = arrow(g, dom, cod);
        let (x, y) = (given(h, "x"), given(h, "y"));
        let parts = Let {
            pat: LetBind::Name(y),
            ty: Some(g.universe(Level::num(2), AT)),
            value: g.local(x, AT),
            body: g.local(y, AT),
        };
        let body = g.let_(parts, AT);
        let of_x = g.universe(Level::num(2), AT);
        let binder = LamBind::Typed { name: x, ty: of_x };
        (ty, g.lam(vec![binder], body, AT))
    });
    let recorded = h.entry.recorded();
    let binders: std::collections::BTreeMap<_, _> = (recorded.iter())
        .filter_map(|i| match i.about {
            About::Name(tok) => Some((tok.0, i.ty.as_str())),
            _ => None,
        })
        .collect();
    let mut shown: Vec<&str> = binders.values().copied().collect();
    shown.sort_unstable();
    assert_eq!(
        shown,
        ["Type 0", "Type 1", "Type 2", "Type 2"],
        "{recorded:#?}"
    );
}

/// A host builds every node and name of a declaration at one place. Each recorded type still says which of them it is about, and a
/// binder that has a written type is recorded too, which an editor would show from the text.
#[test]
fn what_is_built_at_one_place_is_recorded_apart() {
    use crate::elab::{About, InfoKind};
    let mut h = Host::over("");
    h.entry.records();
    // `pick : (A : Type 0) → A → A → A`, `pick = λ A x y. y`
    h.define(("pick", false), |h, g| {
        let a = Var::given(&mut h.names, &nm("A"), BY, AT).expect("a name");
        let (dom, dom2, cod) = (g.local(a, AT), g.local(a, AT), g.local(a, AT));
        let cod = arrow(g, dom2, cod);
        let cod = arrow(g, dom, cod);
        let ty = g.universe(Level::num(0), AT);
        let named = Bind::Named {
            name: a,
            kind: BinderKind::Explicit,
            ty,
        };
        let ty = g.pi(vec![named], cod, AT);
        let [b, x, y] =
            ["A", "x", "y"].map(|n| Var::given(&mut h.names, &nm(n), BY, AT).expect("a name"));
        let body = g.local(y, AT);
        let binds = vec![LamBind::Name(b), LamBind::Name(x), LamBind::Name(y)];
        (ty, g.lam(binds, body, AT))
    });
    let recorded = h.entry.recorded();
    assert!(recorded.iter().all(|i| i.span == AT), "{recorded:#?}");
    records_say_what_they_are_about(&recorded).unwrap();
    // the three uses of `A` in the signature and the use of `y` in the body: four names, each at a node of its own
    let uses: std::collections::BTreeSet<_> = (recorded.iter())
        .filter(|i| i.kind == InfoKind::Name)
        .filter_map(|i| match i.about {
            About::Head(tree, node) => Some((tree, node.0, i.ty.as_str())),
            _ => None,
        })
        .collect();
    let types = |ty: &str| uses.iter().filter(|(_, _, t)| *t == ty).count();
    assert_eq!(
        (uses.len(), types("Type 0"), types("A")),
        (4, 3, 1),
        "{uses:?}"
    );
    // the Π's binder and the λ's three, each by its own token
    let binders: std::collections::BTreeMap<_, _> = (recorded.iter())
        .filter_map(|i| match i.about {
            About::Name(tok) => Some((tok.0, i.ty.as_str())),
            _ => None,
        })
        .collect();
    let mut shown: Vec<&str> = binders.values().copied().collect();
    shown.sort_unstable();
    assert_eq!(shown, ["A", "A", "Type 0", "Type 0"], "{recorded:#?}");
}

/// That a host wants no unfolding help is nothing that a text says, and costs the group no print.
#[test]
fn a_group_that_wants_no_help_is_printed() {
    let mut h = Host::over("");
    h.define(("t", false), |_, g| {
        g.no_unfolding_help();
        (g.universe(Level::num(1), AT), g.universe(Level::num(0), AT))
    });
    assert!(h.printed().text.contains("t = Type 0"));
}

/// The same declaration's print has each name's types at its own place, and its color.
#[test]
fn what_is_built_at_one_place_has_its_types_in_the_print() {
    use antt_ide::TokenKind;
    let mut h = Host::over("");
    h.entry.records();
    h.define(("pick", false), |h, g| {
        let a = Var::given(&mut h.names, &nm("A"), BY, AT).expect("a name");
        let (dom, dom2, cod) = (g.local(a, AT), g.local(a, AT), g.local(a, AT));
        let cod = arrow(g, dom2, cod);
        let cod = arrow(g, dom, cod);
        let ty = g.universe(Level::num(0), AT);
        let named = Bind::Named {
            name: a,
            kind: BinderKind::Explicit,
            ty,
        };
        let ty = g.pi(vec![named], cod, AT);
        let [b, x, y] =
            ["A", "x", "y"].map(|n| Var::given(&mut h.names, &nm(n), BY, AT).expect("a name"));
        let body = g.local(y, AT);
        let binds = vec![LamBind::Name(b), LamBind::Name(x), LamBind::Name(y)];
        (ty, g.lam(binds, body, AT))
    });
    let print = h.entry.printed();
    let shown = |no: Option<u32>| no.map(|no| print.shown[no as usize].text.as_str());
    let said: Vec<_> = (print.places.iter().enumerate())
        .map(|(k, p)| {
            let types = print.types.iter().find(|t| t.place == PlaceId(k as u32));
            (
                &print.text[p.at.start as usize..p.at.end as usize],
                p.kind.expect("each is a name"),
                types.and_then(|t| shown(t.declared)),
                types.and_then(|t| shown(t.here)),
            )
        })
        .collect();
    let declared = Some("(Main) pick : (A : Type 0) → A → A → A");
    let (binder, variable) = (TokenKind::Binder, TokenKind::Variable);
    assert_eq!(
        said,
        [
            ("pick", TokenKind::Definition, declared, None),
            ("A", binder, None, Some("Type 0")),
            ("A", variable, Some("Type 0"), Some("Type 0")),
            ("A", variable, Some("Type 0"), Some("Type 0")),
            ("A", variable, Some("Type 0"), Some("Type 0")),
            ("pick", TokenKind::Definition, declared, None),
            ("A", binder, None, Some("Type 0")),
            ("x", binder, None, Some("A")),
            ("y", binder, None, Some("A")),
            ("y", variable, Some("A"), Some("A")),
        ],
        "{}",
        print.text
    );
}

/// A projection and a record term's label say which field they name, and a use of an item or of a field where that is declared, if a text declares it.
#[test]
fn a_label_says_which_field_it_names() {
    let src = "from Prim.Axiom use Lem\n\nrecord R : Type 0 where\n  it : Unit {0}\n\nrecord S : Type 0 where\n  it : R\n\nf : S → R\nf s = record { it = s.it.it }\n\n\
               L : Type 1\nL = Lem {0}\n\nE : Type 0\nE = Equiv R S\n\n\
               record P : Type 0 where\n  0 : R\n\ng : P → R\ng p = p.0\n\nh : R × R → R\nh q = q.1\n";
    antt_terms::with_large_stack(|stack| {
        let path = std::path::Path::new("Main.antt");
        let first = super::entry::printed(path, src, stack, None, false).expect("it is driven");
        let labels = (first.print.places.iter()).filter(|p| p.stands == Stands::Label);
        let said: Vec<_> = labels
            .map(|p| {
                (
                    p.field.as_deref(),
                    p.declared_at.as_ref().map(|it| it.at.start),
                )
            })
            .collect();
        let [of_r, of_s] = [src.find("it :"), src.rfind("it :")].map(|at| at.map(|at| at as u32));
        let (r, s) = ((Some("Main.R.it"), of_r), (Some("Main.S.it"), of_s));
        let p = (Some("Main.P.0"), src.find("0 : R").map(|at| at as u32));
        assert_eq!(said, [r, s, r, p, (None, None)], "{}", first.print.text);
        let module_of = |item: &str| {
            let used =
                (first.print.places.iter()).find(|p| p.stands == Stands::Global(item.into()));
            (used.expect(item).declared_at.as_ref()).map(|it| &*it.module)
        };
        assert_eq!(
            ["Prim.Unit", "Prim.Axiom.Lem", "Prim.Equiv"].map(module_of),
            [Some("Prim"), Some("Prim.Axiom"), None]
        );
    });
}

/// What a print says of each of its names: the bytes, what is declared, and the type there.
fn said(print: &Printed) -> Vec<(&str, Option<&Shown>, Option<&Shown>)> {
    let shown = |no: Option<u32>| no.map(|no| &print.shown[no as usize]);
    (print.places.iter().enumerate())
        .map(|(k, p)| {
            let types = print.types.iter().find(|t| t.place == PlaceId(k as u32));
            (
                &print.text[p.at.start as usize..p.at.end as usize],
                types.and_then(|t| shown(t.declared)),
                types.and_then(|t| shown(t.here)),
            )
        })
        .collect()
}

/// Two types that read alike may name other things: `A` the module's item, and `A` a variable. Each place has the names of its own.
#[test]
fn types_that_read_alike_keep_their_own_names() {
    let mut h = Host::over("");
    h.entry.records();
    let item = h.define(("A", false), |_, g| {
        (g.universe(Level::num(1), AT), g.universe(Level::num(0), AT))
    });
    // of-the-item : A → A, λ v. v
    h.define(("of-the-item", false), |h, g| {
        let (dom, cod) = (g.global(item, AT), g.global(item, AT));
        let v = Var::given(&mut h.names, &nm("v"), BY, AT).expect("a name");
        let body = g.local(v, AT);
        (arrow(g, dom, cod), g.lam(vec![LamBind::Name(v)], body, AT))
    });
    // of-a-variable : (A : Type 0) → A → A, λ A w. w
    h.define(("of-a-variable", false), |h, g| {
        let a = Var::given(&mut h.names, &nm("A"), BY, AT).expect("a name");
        let (dom, cod) = (g.local(a, AT), g.local(a, AT));
        let cod = arrow(g, dom, cod);
        let named = Bind::Named {
            name: a,
            kind: BinderKind::Explicit,
            ty: g.universe(Level::num(0), AT),
        };
        let ty = g.pi(vec![named], cod, AT);
        let [b, w] = ["A", "w"].map(|n| Var::given(&mut h.names, &nm(n), BY, AT).expect("a name"));
        let body = g.local(w, AT);
        (
            ty,
            g.lam(vec![LamBind::Name(b), LamBind::Name(w)], body, AT),
        )
    });
    let print = h.entry.printed();
    let said = said(&print);
    let names_at = |binder: &str| {
        let (_, _, here) = said
            .iter()
            .find(|(name, ..)| *name == binder)
            .expect("bound");
        let here = here.expect("a binder has its type");
        assert_eq!(here.text, "A");
        here.names
            .iter()
            .map(|(_, to)| to.clone())
            .collect::<Vec<_>>()
    };
    assert_eq!(names_at("v"), [Stands::Global("Main.A".into())]);
    assert_eq!(names_at("w"), []);
}

/// The type at a `let`'s own name does not name that `let`, though it holds its value.
#[test]
fn the_type_of_a_let_does_not_name_the_let() {
    let src = "data N : Type 0 where\n  z : N\n\nk : N → N\nk a = a\n\nabbrev Q : N → Type 0\nQ _ = N\n\n\
               data P (n : N) : Type 0 where\n  p : P n\n\nmk : {n : N} → P n\nmk = p\n\n\
               f : N → N\nf a = let x : Q (k a) = k a in let y : P x = mk in a\n";
    antt_terms::with_large_stack(|stack| {
        let path = std::path::Path::new("Main.antt");
        let first = super::entry::printed(path, src, stack, None, false).expect("it is driven");
        let said = said(&first.print);
        let at = |binder: &str| Some(said.iter().find(|it| it.0 == binder)?.2?.text.as_str());
        assert_eq!([at("x"), at("y")], [Some("Q (k a)"), Some("P x")]);
    });
}

/// A variable's type comes with its computed form, at the binder and at each use.
#[test]
fn the_types_at_names_come_computed() {
    let src = "data N : Type 0 where\n  z : N\n\nabbrev Q : N → Type 0\nQ _ = N\n\nf : Q z → N → N\nf a b = a\n";
    antt_terms::with_large_stack(|stack| {
        let path = std::path::Path::new("Main.antt");
        let print = super::entry::printed(path, src, stack, None, false).expect("it is driven");
        let print = print.print;
        let text = |no: Option<u32>| Some(print.shown[no? as usize].text.as_str());
        let last = print
            .types
            .iter()
            .rev()
            .take(3)
            .map(|t| [t.declared, t.declared_computed, t.here, t.here_computed].map(text));
        let (stated, computed) = (Some("Q z"), Some("N"));
        assert_eq!(
            Vec::from_iter(last),
            [
                [stated, computed, computed, None],
                [None, None, computed, None],
                [None, None, stated, computed],
            ]
        );
    });
}

/// A declaration that is refused may share its name with one that was admitted. A use of the name means the admitted one, and is shown so.
#[test]
fn a_refused_declaration_does_not_hide_the_admitted_one_of_its_name() {
    let mut h = Host::over("");
    h.entry.records();
    let a = h.define(("a", false), |_, g| {
        (g.universe(Level::num(1), AT), g.universe(Level::num(0), AT))
    });
    // a : Type 0, a = Type 0, which is ill-typed: the session takes the group, and the elaborator rejects it, which leaves a row
    let mut g = h.b.group(&[], &[]);
    let (ty, body) = (g.universe(Level::num(0), AT), g.universe(Level::num(0), AT));
    g.clause(Lhs::Alias, body, Vec::new(), AT);
    let again = h.names.given(&nm("a"), BY, AT).expect("a name");
    let out = h
        .entry
        .submit(&h.names, &g.function(again, ty).expect("closes"));
    assert!(out.refused.is_none(), "{:?}", out.refused);
    let statuses: Vec<_> = out.reports.iter().map(|d| d.status).collect();
    assert_eq!(statuses, [Status::Rejected]);
    h.define(("b", false), |_, g| {
        (g.universe(Level::num(1), AT), g.global(a, AT))
    });
    let print = h.entry.printed();
    let said = said(&print);
    let (name, declared, _) = said.last().expect("the use");
    assert_eq!(
        (*name, declared.map(|s| s.text.as_str())),
        ("a", Some("(Main) a : Type 1")),
        "{}",
        print.text
    );
}

/// A tactic that the host does not lend is no name in the term. Its path leads to it, and so does a leaf; the other tactics stay; and the print reads back.
#[test]
fn a_tactic_that_is_not_lent_is_reached_by_its_path_or_a_leaf() {
    use crate::session::entry::{GuestBrings, GuestUse};
    const TEXT: &str =
        "(A : Type 0) (x : A) → Path A x x\nλ B x. search\nλ C x. Prim.search\nλ D x. cc\n";
    let line = |n: usize| {
        let line = TEXT.lines().nth(n).expect("a line");
        let from = TEXT.find(line).expect("its place");
        Span::new(from, from + line.len())
    };
    let scope = |leaf: bool| {
        let (path, rename) = (vec![nm("Prim"), nm("search")], None);
        let brings = GuestBrings::Item { rename };
        GuestScope {
            uses: Vec::from_iter(leaf.then(|| GuestUse::new(path, false, brings))),
            tactics_not_lent: vec![nm("search"), nm("grind")],
            ..GuestScope::default()
        }
    };
    let mut h = Host::over(TEXT);
    let mut g = h.b.group(&[], &[]);
    let bare = h.entry.term(&mut h.names, &mut g, line(1), &scope(false));
    let refused = bare.expect_err("not in scope").message.finding();
    assert!(refused.contains("`search` is not in scope"), "{refused}");
    for (name, n, leaf) in [("leaf", 1, true), ("path", 2, false), ("other", 3, false)] {
        h.define((name, false), |h, g| {
            let mut read = |n| h.entry.term(&mut h.names, g, line(n), &scope(leaf));
            (read(0).expect("a type"), read(n).expect(name))
        });
    }
    let print = h.printed().text;
    assert!(print.ends_with("other = λ D x. cc\n"), "{print}");
}

#[test]
fn a_tactic_that_is_refused_is_reached_by_no_name() {
    use crate::session::entry::{GuestBrings, GuestUse};
    for (text, said) in [
        ("search", "`search` is not in scope"),
        ("Prim.search", "may not be called"),
        ("other", "may not be called"),
        ("lent", "may not be called"),
        ("first_of (cc, other)", "may not be called"),
        ("let search = Type 0 in search", ""),
        ("cc", ""),
    ] {
        let mut h = Host::over(text);
        let search = h.entry.prelude().named("search")[0].global;
        let (path, rename) = (vec![nm("Prim"), nm("search")], Some(nm("other")));
        let scope = GuestScope {
            uses: vec![GuestUse::new(path, false, GuestBrings::Item { rename })],
            globals: vec![crate::scope::Import::lent(&nm("lent"), search, None)],
            tactics_refused: vec![nm("search")],
            ..GuestScope::default()
        };
        let mut g = h.b.group(&[], &[]);
        let read = (h.entry).term(&mut h.names, &mut g, Span::new(0, text.len()), &scope);
        let refused = read.err().map_or(String::new(), |it| it.message.finding());
        assert!(refused.contains(said), "{text}: {refused}");
        assert_eq!(refused.is_empty(), said.is_empty(), "{text}: {refused}");
    }
}

/// A term that antt read from the host's text is written from its tree, as all else is, and its author's words stand above the group, to the letter, as comment lines. The
/// names in it have their places, each with the bytes of the host's text that it was read from.
#[test]
fn an_authors_term_is_written_from_its_tree_under_its_authors_words() {
    const TEXT: &str = "-- the author's file\nλ  a.   keep a  -- so\n";
    let at = |word: &str| {
        let from = TEXT.find(word).expect("the text has it");
        Span::new(from, from + word.len())
    };
    let stretch = at("λ  a.   keep a");
    let mut h = Host::over(TEXT);
    let t = h.define(("T", false), |_, g| {
        (g.universe(Level::num(1), AT), g.universe(Level::num(0), AT))
    });
    let endo = |g: &mut Group<'static>| {
        let (a, b) = (g.global(t, AT), g.global(t, AT));
        arrow(g, a, b)
    };
    let keep = h.define(("keep", false), |h, g| {
        let x = Var::generated(&mut h.names, &nm("x"), BY, AT).expect("a hint");
        let body = g.local(x, AT);
        (endo(g), g.lam(vec![LamBind::Name(x)], body, AT))
    });
    h.define(("f", false), |h, g| {
        let scope = GuestScope {
            globals: vec![crate::scope::Import::lent(&nm("keep"), keep, None)],
            ..GuestScope::default()
        };
        let read = h.entry.term(&mut h.names, g, stretch, &scope);
        (endo(g), read.unwrap_or_else(|e| panic!("{e:?}")))
    });
    let print = h.printed();
    let group =
        "-- in `f` its author wrote:\n--   λ  a.   keep a\nabbrev pub f : T → T\nf = λ a. keep a\n";
    assert!(
        print.text.ends_with(group) && !print.incomplete,
        "{}",
        print.text
    );
    let text = |p: &Place| &print.text[p.at.start as usize..p.at.end as usize];
    assert!(print.places.iter().all(|p| p.stands != Stands::Written));
    // the names in it, each with the bytes of the host's text that it was read from
    let first = print.places.len() - 3;
    let within: Vec<_> = (print.places[first..].iter())
        .map(|p| (text(p), p.from.text(TEXT), p.stands.clone()))
        .collect();
    let bound = PlaceId(first as u32);
    assert_eq!(
        within,
        [
            ("a", "a", Stands::Bound),
            ("keep", "keep", Stands::Global("Main.keep".into())),
            ("a", "a", Stands::Local(bound)),
        ]
    );
}

/// An operator's application is written in operator form where a text could write it so: where the bare name and a fixity are in
/// force. Elsewhere it is written prefix; a section cannot be, and costs its group its print.
#[test]
fn an_operator_with_no_fixity_in_force_is_written_prefix() {
    let mut h = Host::over("");
    let t = h.define(("T", false), |_, g| {
        (g.universe(Level::num(1), AT), g.universe(Level::num(0), AT))
    });
    let arrows = |g: &mut Group<'static>, n: usize| {
        let mut ty = g.global(t, AT);
        for _ in 0..n {
            let dom = g.global(t, AT);
            ty = arrow(g, dom, ty);
        }
        ty
    };
    let first = |h: &mut Host, g: &mut Group<'static>| {
        let x = Var::generated(&mut h.names, &nm("x"), BY, AT).expect("a hint");
        let y = Var::generated(&mut h.names, &nm("y"), BY, AT).expect("a hint");
        let body = g.local(x, AT);
        g.lam(vec![LamBind::Name(x), LamBind::Name(y)], body, AT)
    };
    let bare = h.define(("◌⊕◌", false), |h, g| (arrows(g, 2), first(h, g)));
    // (the same with a fixity, which its own group declares)
    let mut g = h.b.group(&[], &[]);
    let (ty, body) = (arrows(&mut g, 2), first(&mut h, &mut g));
    g.clause(Lhs::Alias, body, Vec::new(), AT);
    let name = h.names.given(&nm("◌⊗◌"), BY, AT).expect("a name");
    g.fixity(
        name,
        Fixity {
            assoc: Assoc::Left,
            level: 6,
        },
    );
    let out = h
        .entry
        .submit(&h.names, &g.function(name, ty).expect("closes"));
    let fixed = out.minted[0].1;
    for (name, op) in [("plain", bare), ("fixed", fixed)] {
        h.define((name, false), |h, g| {
            let a = Var::given(&mut h.names, &nm("a"), BY, AT).expect("a name");
            let (l, m, r) = (g.local(a, AT), g.local(a, AT), g.local(a, AT));
            let inner = g.op_app(OpHead::Global(op), vec![AT], vec![Some(l), Some(m)], AT);
            let whole = g.op_app(OpHead::Global(op), vec![AT], vec![Some(inner), Some(r)], AT);
            (arrows(g, 1), g.lam(vec![LamBind::Name(a)], whole, AT))
        });
        h.define((&format!("{name}-section"), false), |h, g| {
            let a = Var::given(&mut h.names, &nm("a"), BY, AT).expect("a name");
            let r = g.local(a, AT);
            let section = g.op_app(OpHead::Global(op), vec![AT], vec![None, Some(r)], AT);
            (arrows(g, 2), g.lam(vec![LamBind::Name(a)], section, AT))
        });
        h.define((&format!("{name}-open-at-the-end"), false), |h, g| {
            let a = Var::given(&mut h.names, &nm("a"), BY, AT).expect("a name");
            let l = g.local(a, AT);
            let section = g.op_app(OpHead::Global(op), vec![AT], vec![Some(l), None], AT);
            (arrows(g, 2), g.lam(vec![LamBind::Name(a)], section, AT))
        });
    }
    let print = h.entry.printed();
    assert_eq!(print.read_otherwise, Vec::new(), "{}", print.text);
    for line in [
        "plain = λ a. ◌⊕◌ (◌⊕◌ a a) a\n",
        "-- `plain-section` is left out of this print (no verdict changes): it holds an operator with a place left open, a section, which this print cannot write here",
        "-- `plain-open-at-the-end` is left out of this print (no verdict changes): it holds an operator with a place left open, a section, which this print cannot write here",
        "infixl 6 ◌⊗◌\nabbrev pub ◌⊗◌ : T → T → T\n",
        "fixed = λ a. a ⊗ a ⊗ a\n",
        "fixed-section = λ a. ◌⊗ a\n",
        "fixed-open-at-the-end = λ a. a ⊗◌\n",
    ] {
        assert!(print.text.contains(line), "no {line:?} in\n{}", print.text);
    }
}

/// Where an implicit binder hides another of its name, the surface language has no way yet to say what was built: the group is left out, and a line says why.
#[test]
fn a_label_that_a_label_hides_costs_the_group_its_print() {
    let mut h = Host::over("");
    let mut g = h.b.group(&[], &[]);
    let outer = Var::given(&mut h.names, &nm("A"), BY, AT).expect("a name");
    let inner = Var::given(&mut h.names, &nm("A"), BY, AT).expect("a name");
    let implicit = |g: &mut Group<'static>, name| Bind::Named {
        name,
        kind: BinderKind::Implicit,
        ty: g.universe(Level::num(0), AT),
    };
    let (dom, cod) = (g.local(outer, AT), g.local(outer, AT));
    let cod = arrow(&mut g, dom, cod);
    let binders = vec![implicit(&mut g, outer), implicit(&mut g, inner)];
    let ty = g.pi(binders, cod, AT);
    let x = Var::given(&mut h.names, &nm("x"), BY, AT).expect("a name");
    let body = g.local(x, AT);
    let body = g.lam(vec![LamBind::Name(x)], body, AT);
    g.clause(Lhs::Alias, body, Vec::new(), AT);
    let name = h.names.given(&nm("f"), BY, AT).expect("a name");
    h.entry
        .submit(&h.names, &g.function(name, ty).expect("closes"));
    let print = h.entry.printed();
    assert!(
        print.text.ends_with(&hidden("A")) && print.incomplete,
        "{}",
        print.text
    );
}

/// A host bounds a level parameter, and the print says so. A bound that names no earlier parameter is refused.
#[test]
fn a_host_bounds_a_level_parameter() {
    for (named, admitted) in [(0, true), (1, false)] {
        let mut h = Host::over("");
        let levels = ["a", "b"].map(|it| h.names.given(&nm(it), BY, AT).expect("a name"));
        let mut g = h.b.group(&levels, &[]);
        let least = g.level_plus(Level::param(named), 1, AT);
        g.level_at_least(1, least, AT);
        let (ty, body) = (
            g.universe(Level::param(1), AT),
            g.universe(Level::param(0), AT),
        );
        let (dom, x) = (
            g.universe(Level::param(1), AT),
            Var::given(&mut h.names, &nm("x"), BY, AT),
        );
        let x = x.expect("a name");
        let ty = arrow(&mut g, dom, ty);
        let own = g.local(x, AT);
        let both = [own, body].map(|ty| Bind::Domain {
            kind: BinderKind::Explicit,
            ty,
            marker: AT,
        });
        let body = g.times(both.into(), AT);
        let body = g.lam(vec![LamBind::Name(x)], body, AT);
        g.clause(Lhs::Alias, body, Vec::new(), AT);
        let name = h.names.given(&nm("f"), BY, AT).expect("a name");
        let out = (h.entry).submit(&h.names, &g.function(name, ty).expect("closes"));
        assert_eq!(out.refused.is_none(), admitted);
        let print = h.entry.printed();
        assert_eq!(
            print.text.contains("f {a (b ≥ a + 1)} : Type b → Type b"),
            admitted
        );
        assert!(print.read_otherwise.is_empty(), "{}", print.text);
    }
}

/// A field's label is a pun: where it hides what a later field means, or what cannot give way hides it, the print parts its binder from it. Each record reads back as the item that was built.
#[test]
fn a_fields_binder_gives_way_behind_its_label() {
    type Fields = fn(&mut Group<'static>, &mut dyn FnMut(&str) -> Var<'static>, Var<'static>);
    fn types(g: &mut Group<'static>) -> Node {
        g.universe(Level::num(0), AT)
    }
    fn implicit(g: &mut Group<'static>, name: Var<'static>) -> Bind<'static> {
        let (kind, ty) = (BinderKind::Implicit, types(g));
        Bind::Named { name, kind, ty }
    }
    let shapes: [(Fields, &str); 4] = [
        // a label hides a field, and a label further out
        (
            |g, var, _| {
                let [w, met, w1, d, w2, e, f] = ["W", "met", "W", "D", "W", "E", "F"].map(var);
                let ty = types(g);
                g.field_decl(w, ty, None);
                let inner = vec![(w2, types(g)), (e, g.local(w1, AT)), (f, g.local(w, AT))];
                let fields = vec![(w1, types(g)), (d, g.record_type(inner, AT))];
                let ty = g.record_type(fields, AT);
                g.field_decl(met, ty, None);
            },
            "pub met : record { W as W' : Type 0; D : record { W as W'' : Type 0; E : W'; F : W }",
        ),
        // an implicit binder hides a field
        (
            |g, var, _| {
                let [u, ens, inner] = ["u", "ens", "u"].map(var);
                let ty = types(g);
                g.field_decl(u, ty, None);
                let (dom, cod) = (g.local(inner, AT), g.local(u, AT));
                let (binder, cod) = (implicit(g, inner), arrow(g, dom, cod));
                let ty = g.pi(vec![binder], cod, AT);
                g.field_decl(ens, ty, None);
            },
            "pub u as u' : Type 0 pub ens : {u : Type 0} → u → u'",
        ),
        // a label hides a field that takes an implicit argument
        (
            |g, var, _| {
                let [f, a, met, inner, e, x] = ["f", "A", "met", "f", "e", "x"].map(var);
                let (dom, cod) = (g.local(a, AT), types(g));
                let (binder, cod) = (implicit(g, a), arrow(g, dom, cod));
                let ty = g.pi(vec![binder], cod, AT);
                g.field_decl(f, ty, None);
                let (head, arg, ty) = (g.local(f, AT), g.local(x, AT), g.local(inner, AT));
                let (kind, cod) = (
                    BinderKind::Explicit,
                    g.app(head, Argument::Explicit(arg), AT),
                );
                let over = g.pi(vec![Bind::Named { name: x, kind, ty }], cod, AT);
                let fields = vec![(inner, types(g)), (e, over)];
                let ty = g.record_type(fields, AT);
                g.field_decl(met, ty, None);
            },
            "pub met : record { f as f' : Type 0; e : (x : f') → f x }",
        ),
        // a label hides a parameter
        (
            |g, var, p| {
                let [met, inner, e] = ["met", "P", "e"].map(var);
                let fields = vec![(inner, types(g)), (e, g.local(p, AT))];
                let ty = g.record_type(fields, AT);
                g.field_decl(met, ty, None);
            },
            "pub met : record { P as P' : Type 0; e : P }",
        ),
    ];
    // (the parameter `P` is the record's own, or a block's)
    for ((fields, wanted), own) in shapes.iter().flat_map(|it| [(it, true), (it, false)]) {
        let mut c = Citing::of(&[("lib.Low", LOW)]);
        let two = c.item("lib.Low", "two");
        let p = Var::given(&mut c.h.names, &nm("P"), BY, AT).expect("a name");
        let block = (!own).then(|| c.block(p, two));
        let mut g = c.h.b.group(&[], &Vec::from_iter(&block));
        let names = &mut c.h.names;
        let mut var = |name: &str| Var::given(names, &nm(name), BY, AT).expect("a name");
        fields(&mut g, &mut var, p);
        let params = Vec::from_iter(own.then(|| Bind::Named {
            name: p,
            kind: BinderKind::Explicit,
            ty: g.global(two, AT),
        }));
        let ty = g.universe(Level::num(1), AT);
        let name = c.h.names.given(&nm("Over"), BY, AT).expect("a name");
        let record = g.record(name, params, ty).expect("closes");
        let out = c.h.entry.submit(&c.h.names, &record);
        assert!(out.refused.is_none(), "{:?}", out.refused);
        let text = c.printed();
        let flat = text.split_whitespace().collect::<Vec<_>>().join(" ");
        assert!(flat.contains(wanted), "{text}");
    }
}

/// Parted from its label, a binder would bring the field that the label hides into the reach of a tactic's call: such a group is left out.
#[test]
fn a_fields_binder_does_not_give_way_over_a_tactics_call() {
    let mut c = Citing::of(&[]);
    let (n, _) = c.data_with_nil("N");
    let search = c.h.entry.prelude().named("search")[0].global;
    // record R where P : N → Type 0; o : N; m : record { o : N ; a : P <the outer o> ; b : P search }
    let mut g = c.h.b.group(&[], &[]);
    let var = |name| Var::given(&mut c.h.names, &nm(name), BY, AT).expect("a name");
    let [p, o, m, inner, a, b] = ["P", "o", "m", "o", "a", "b"].map(var);
    let (dom, cod) = (g.global(n, AT), g.universe(Level::num(0), AT));
    let ty = arrow(&mut g, dom, cod);
    g.field_decl(p, ty, None);
    let ty = g.global(n, AT);
    g.field_decl(o, ty, None);
    let args = [g.local(o, AT), g.tactic(search, 1, AT, Vec::new(), AT)];
    let [at_it, found] = args.map(|arg| {
        let head = g.local(p, AT);
        g.app(head, Argument::Explicit(arg), AT)
    });
    let fields = vec![(inner, g.global(n, AT)), (a, at_it), (b, found)];
    let ty = g.record_type(fields, AT);
    g.field_decl(m, ty, None);
    let ty = g.universe(Level::num(1), AT);
    let name = c.h.names.given(&nm("R"), BY, AT).expect("a name");
    let record = g.record(name, Vec::new(), ty).expect("closes");
    c.h.entry.submit(&c.h.names, &record);
    let print = c.h.entry.printed();
    assert!(print.text.contains("`R` is left out"), "{}", print.text);
}

/// A later field's mention of a numbered field is printed in marks, in a declared record and in a record type with no name, and a label of the same number gives way to it.
#[test]
fn a_numbered_field_that_a_later_one_mentions_reads_back() {
    let mut h = Host::over("");
    let mut g = h.b.group(&[], &[]);
    let [first, inner, second] = [0, 0, 1].map(|k| {
        let label = h.names.numbered(k, BY, AT).expect("a label");
        Var::of(&h.names, label)
    });
    let mut var = |name| Var::given(&mut h.names, &nm(name), BY, AT).expect("a name");
    let [ok, nest, far] = ["ok", "nest", "far"].map(&mut var);
    let ty = g.universe(Level::num(0), AT);
    g.field_decl(first, ty, None);
    let ty = g.local(first, AT);
    g.field_decl(ok, ty, None);
    let fields = vec![
        (inner, g.universe(Level::num(0), AT)),
        (second, g.local(inner, AT)),
        (far, g.local(first, AT)),
    ];
    let ty = g.record_type(fields, AT);
    g.field_decl(nest, ty, None);
    let ty = g.universe(Level::num(1), AT);
    let name = h.names.given(&nm("Percent"), BY, AT).expect("a name");
    let out = (h.entry).submit(&h.names, &g.record(name, Vec::new(), ty).expect("closes"));
    assert!(out.refused.is_none(), "{:?}", out.refused);
    let print = h.printed();
    let flat = print.text.split_whitespace().collect::<Vec<_>>().join(" ");
    let fields =
        "pub 0 : Type 0 pub ok : «0» pub nest : record { 0 as 0' : Type 0; 1 : 0'; far : «0» }";
    assert!(flat.contains(fields) && !print.incomplete, "{}", print.text);
}

/// A binder that was built apart from its label is printed so, and gives way to a label.
#[test]
fn a_binder_apart_from_its_label_reads_back() {
    let mut h = Host::over("");
    let mut g = h.b.group(&[], &[]);
    let last = Var::given(&mut h.names, &nm("last"), BY, AT).expect("a name");
    let made = Var::generated(&mut h.names, &nm("last"), BY, AT).expect("a hint");
    let other = h.names.given(&nm("other"), BY, AT).expect("a name");
    let ty = g.universe(Level::num(0), AT);
    g.field_decl_as(other, made, ty, None);
    let ty = g.local(made, AT);
    g.field_decl(last, ty, None);
    let ty = g.universe(Level::num(1), AT);
    let name = h.names.given(&nm("R"), BY, AT).expect("a name");
    let out = (h.entry).submit(&h.names, &g.record(name, Vec::new(), ty).expect("closes"));
    assert!(out.refused.is_none(), "{:?}", out.refused);
    let print = h.printed();
    let flat = print.text.split_whitespace().collect::<Vec<_>>().join(" ");
    let fields = "pub other as last' : Type 0 pub last : last'";
    assert!(flat.contains(fields) && !print.incomplete, "{}", print.text);
}

/// A record type with no field is printed bare where a type is read. Elsewhere nothing tells it from its own value, and a typed `let` names it.
#[test]
fn a_built_record_type_with_no_field_is_printed_in_a_function_type() {
    let mut h = Host::over("");
    h.define(("T", false), |_, g| {
        let (dom, cod) = (g.record_type(Vec::new(), AT), g.record_type(Vec::new(), AT));
        (g.universe(Level::num(0), AT), arrow(g, dom, cod))
    });
    let print = h.printed();
    assert!(
        print.text.contains("T = record {} → record {}"),
        "{}",
        print.text
    );
    let mut h = Host::over("");
    h.define(("U", false), |h, g| {
        let x = Var::given(&mut h.names, &nm("x"), BY, AT).expect("a name");
        let (pat, ty) = (LetBind::Name(x), None);
        let (value, body) = (g.record_type(Vec::new(), AT), g.local(x, AT));
        let bound = Let {
            pat,
            ty,
            value,
            body,
        };
        (g.universe(Level::num(0), AT), g.let_(bound, AT))
    });
    h.define(("u", false), |_, g| {
        (g.record_type(Vec::new(), AT), g.record_lit(Vec::new(), AT))
    });
    let print = h.printed();
    for line in [
        "U = let x = (let T : Type 0 = record {} in T) in x\n",
        "u : record {}\nu = record {}\n",
    ] {
        assert!(print.text.contains(line), "{}", print.text);
    }
}

/// A `let` of a variable that a host built over a record type is written, and its name hides nothing from a tactic's call.
#[test]
fn a_built_let_over_a_record_type_reads_back_as_it_was_built() {
    for by_search in [false, true] {
        let mut c = Citing::of(&[]);
        let ((n, _), (m, _)) = (c.data_with_nil("N"), c.data_with_nil("M"));
        let search = c.h.entry.prelude().named("search")[0].global;
        // λ P z o q. (let x = q in record { a : P search }) × let x = z in P x, where `x` is generated under the hint `o`
        c.h.define(("pick", false), |h, g| {
            let mut var = |name| Var::given(&mut h.names, &nm(name), BY, AT).expect("a name");
            let [p, z, o, q, a] = ["P", "z", "o", "q", "a"].map(&mut var);
            let x = Var::generated(&mut h.names, &nm("o"), BY, AT).expect("a hint");
            let named = |g: &mut Group<'static>, y, arg: Node, in_a_record| {
                let (head, value) = (g.local(p, AT), g.local(y, AT));
                let mut body = g.app(head, Argument::Explicit(arg), AT);
                if in_a_record {
                    body = g.record_type(vec![(a, body)], AT);
                }
                let (pat, ty) = (LetBind::Name(x), None);
                Bind::Domain {
                    kind: BinderKind::Explicit,
                    ty: g.let_(
                        Let {
                            pat,
                            ty,
                            value,
                            body,
                        },
                        AT,
                    ),
                    marker: AT,
                }
            };
            let arg = match by_search {
                true => g.tactic(search, 1, AT, Vec::new(), AT),
                false => g.local(o, AT),
            };
            let first = named(g, q, arg, true);
            let arg = g.local(x, AT);
            let second = named(g, z, arg, false);
            let body = g.times(vec![first, second], AT);
            let body = g.lam([p, z, o, q].map(LamBind::Name).into(), body, AT);
            let mut ty = g.universe(Level::num(0), AT);
            for of in [m, n, n] {
                let dom = g.global(of, AT);
                ty = arrow(g, dom, ty);
            }
            let (dom, cod) = (g.global(n, AT), g.universe(Level::num(0), AT));
            let dom = arrow(g, dom, cod);
            (arrow(g, dom, ty), body)
        });
        c.printed();
    }
}

/// What the print says of `f` where `name` in it is hidden by one that cannot be respelled.
fn hidden(name: &str) -> String {
    format!(
        "-- `f` is left out of this print (no verdict changes): `{name}` is hidden in it by a nearer `{name}` that cannot be respelled, and the surface language has no way yet to say which is meant\n"
    )
}

/// `T : Type 1`, and an `f` in which a label hides it. `f : {T : Type 0} → T → T`, `f {T} x = T`, where the last `T` of the signature is the item; or `f : {T : Type 0} → T → Type 1`, where the clause's is.
fn an_item_that_a_label_hides(in_the_signature: bool) -> Host {
    let mut h = Host::over("");
    let t = h.define(("T", false), |_, g| {
        (g.universe(Level::num(1), AT), g.universe(Level::num(0), AT))
    });
    let mut g = h.b.group(&[], &[]);
    let implicit = Var::given(&mut h.names, &nm("T"), BY, AT).expect("a name");
    let hides = Bind::Named {
        name: implicit,
        kind: BinderKind::Implicit,
        ty: g.universe(Level::num(0), AT),
    };
    let label = h.names.given(&nm("T"), BY, AT).expect("a name");
    let bound = Var::of(&h.names, label);
    let x = Var::given(&mut h.names, &nm("x"), BY, AT).expect("a name");
    let (cod, body) = match in_the_signature {
        true => (g.global(t, AT), g.local(bound, AT)),
        false => (g.universe(Level::num(1), AT), g.global(t, AT)),
    };
    let dom = g.local(implicit, AT);
    let cod = arrow(&mut g, dom, cod);
    let ty = g.pi(vec![hides], cod, AT);
    let lhs = Lhs::Patterns {
        pats: vec![
            ArgPat::named(label, Pat::var(bound)),
            ArgPat::explicit(Pat::var(x)),
        ],
        head_parts: vec![AT],
    };
    g.clause(lhs, body, Vec::new(), AT);
    let name = h.names.given(&nm("f"), BY, AT).expect("a name");
    h.entry
        .submit(&h.names, &g.function(name, ty).expect("closes"));
    h
}

/// So does an item that a label hides and that has no other way to be written: here the module's own `T`, in the signature, under the implicit binder `{T : Type 0}`. The rest of the module is
/// printed, and parses.
#[test]
fn an_item_that_a_label_hides_costs_the_group_its_print() {
    let print = an_item_that_a_label_hides(true).entry.printed();
    let rest = "abbrev pub T : Type 1\nT = Type 0\n\n";
    assert_eq!(print.text, format!("{rest}{}", hidden("T")));
    assert_eq!(print.read_otherwise, Vec::new(), "{}", print.text);
}

/// Where the label that hides the item is a clause's pun, the pun is written out, and its variable alone is respelled.
#[test]
fn a_pun_that_hides_an_item_is_written_out() {
    let print = an_item_that_a_label_hides(false).printed();
    let f = "abbrev pub f : {T : Type 0} → T → Type 1\nf {T = T'} x = T\n";
    assert!(print.text.ends_with(f), "{}", print.text);
}

/// Shapes that the builder takes and no text of antt's gives are written as a text that means the same.
#[test]
fn shapes_that_no_text_gives_read_back() {
    let mut h = Host::over("");
    let t = h.define(("T", false), |_, g| {
        (g.universe(Level::num(1), AT), g.universe(Level::num(0), AT))
    });
    let named = |h: &mut Host, g: &mut Group<'static>, name: &str| Bind::Named {
        name: Var::given(&mut h.names, &nm(name), BY, AT).expect("a name"),
        kind: BinderKind::Explicit,
        ty: g.global(t, AT),
    };
    // a product whose last component shares its type, and so its binder's brackets, with the one before it
    h.define(("product", false), |h, g| {
        let again = Bind::Again {
            name: Var::given(&mut h.names, &nm("b"), BY, AT).expect("a name"),
        };
        let components = vec![named(h, g, "a"), again];
        (g.universe(Level::num(1), AT), g.times(components, AT))
    });
    // a product whose first component has a generated name, which the second one's type mentions
    h.define(("dependent", false), |h, g| {
        let x = Var::generated(&mut h.names, &nm("x"), BY, AT).expect("a hint");
        let first = Bind::Named {
            name: x,
            kind: BinderKind::Explicit,
            ty: g.universe(Level::num(0), AT),
        };
        let second = Bind::Domain {
            kind: BinderKind::Explicit,
            ty: g.local(x, AT),
            marker: AT,
        };
        let product = g.times(vec![first, second], AT);
        (g.universe(Level::num(1), AT), product)
    });
    // one Π over a named binder and an unnamed domain
    h.define(("mixed", false), |h, g| {
        let domain = Bind::Domain {
            kind: BinderKind::Explicit,
            ty: g.global(t, AT),
            marker: AT,
        };
        let (binders, cod) = (vec![named(h, g, "x"), domain], g.global(t, AT));
        (g.universe(Level::num(1), AT), g.pi(binders, cod, AT))
    });
    // a private block whose members say nothing of themselves
    let members = [("Even", "even"), ("Odd", "odd")].map(|(sort, con)| {
        let mut g = h.b.group(&[], &[]);
        let [sort, con] = [sort, con].map(|name| h.names.given(&nm(name), BY, AT).expect("a name"));
        let own = g.sibling(sort, AT);
        g.constructor_decl(&[con], own);
        let ty = g.universe(Level::num(0), AT);
        g.data(sort, Vec::new(), ty).expect("closes")
    });
    let block = crate::build::mutual(&[], members.into(), true).expect("closes");
    assert!(h.entry.submit(&h.names, &block).refused.is_none());
    // a binder whose hint is a level parameter's name
    let level = h.names.given(&nm("ℓ"), BY, AT).expect("a name");
    let mut g = h.b.group(&[level], &[]);
    let a = Var::given(&mut h.names, &nm("A"), BY, AT).expect("a name");
    let (dom, cod) = (g.local(a, AT), g.local(a, AT));
    let cod = arrow(&mut g, dom, cod);
    let of_a = Bind::Named {
        name: a,
        kind: BinderKind::Explicit,
        ty: g.universe(Level::param(0), AT),
    };
    let ty = g.pi(vec![of_a], cod, AT);
    let a = Var::given(&mut h.names, &nm("A"), BY, AT).expect("a name");
    let x = Var::generated(&mut h.names, &nm("ℓ"), BY, AT).expect("a hint");
    let body = g.local(x, AT);
    let body = g.lam(vec![LamBind::Name(a), LamBind::Name(x)], body, AT);
    g.clause(Lhs::Alias, body, Vec::new(), AT);
    let name = h.names.given(&nm("id"), BY, AT).expect("a name");
    assert!(
        h.entry
            .submit(&h.names, &g.function(name, ty).expect("closes"))
            .refused
            .is_none()
    );
    let print = h.printed();
    for line in [
        "product = (a : T) × T\n",
        "dependent = (x : Type 0) × x\n",
        "mixed = (x : T) → T → T\n",
        "mutual\n  data Even : Type 0 where\n    even : Even\n\n  data Odd : Type 0 where\n",
        "id = λ A ℓ'. ℓ'\n",
    ] {
        assert!(print.text.contains(line), "no {line:?} in\n{}", print.text);
    }
}

/// What the functions of a `mutual` block share is admitted under the first one's name, wherever a host put their names: at one place, or the second before the first. So the
/// print reads back to the same kernel items. (Formerly the name went by place.)
#[test]
fn a_mutual_block_reads_back_to_the_same_items_wherever_its_names_stand() {
    let at = |at: usize| Span::at(at);
    for places in [[AT, AT], [at(0), at(1)], [at(1), at(0)]] {
        let mut h = Host::over("ab");
        let given =
            |h: &mut Host, name: &str, at| h.names.given(&nm(name), BY, at).expect("a name");
        // mutual data Even where zero : Even; even : Odd → Even; data Odd where odd : Even → Odd
        let [e, o, zero, even, odd] =
            ["Even", "Odd", "zero", "even", "odd"].map(|name| given(&mut h, name, AT));
        let sorts = [(e, o, even), (o, e, odd)].map(|(sort, other, con)| {
            let mut g = h.b.group(&[], &[]);
            if sort == e {
                let own = g.sibling(sort, AT);
                g.constructor_decl(&[zero], own);
            }
            let (dom, cod) = (g.sibling(other, AT), g.sibling(sort, AT));
            let ty = arrow(&mut g, dom, cod);
            g.constructor_decl(&[con], ty);
            let ty = g.universe(Level::num(0), AT);
            g.data(sort, Vec::new(), ty).expect("closes")
        });
        let block = crate::build::mutual(&[], sorts.into(), false).expect("closes");
        let out = h.entry.submit(&h.names, &block);
        let id = |name| {
            out.minted
                .iter()
                .find(|(n, _)| *n == name)
                .expect("declared")
                .1
        };
        let [e, o, zero, even, odd] = [e, o, zero, even, odd].map(id);
        // mutual f : Even → Even; f zero = zero; f (even x) = g x; g : Odd → Even; g (odd x) = f x
        let (f, g_) = (given(&mut h, "f", places[0]), given(&mut h, "g", places[1]));
        let members = [(f, e, even, g_), (g_, o, odd, f)].map(|(name, dom, con, calls)| {
            let mut g = h.b.group(&[], &[]);
            let (dom, cod) = (g.global(dom, AT), g.global(e, AT));
            let ty = arrow(&mut g, dom, cod);
            let lhs = |pat| Lhs::Patterns {
                pats: vec![ArgPat::explicit(pat)],
                head_parts: vec![AT],
            };
            if name == f {
                let pat = g.pat_con(PatHead::Con(vec![zero]), Vec::new(), AT);
                let body = g.constructor_ref(vec![zero], AT);
                g.clause(lhs(pat), body, Vec::new(), AT);
            }
            let x = Var::generated(&mut h.names, &nm("x"), BY, AT).expect("a hint");
            let inner = vec![ArgPat::explicit(Pat::var(x))];
            let pat = g.pat_con(PatHead::Con(vec![con]), inner, AT);
            let (head, arg) = (g.sibling(calls, AT), g.local(x, AT));
            let body = g.app(head, Argument::Explicit(arg), AT);
            g.clause(lhs(pat), body, Vec::new(), AT);
            g.function(name, ty).expect("closes")
        });
        let block = crate::build::mutual(&[], members.into(), false).expect("closes");
        let out = h.entry.submit(&h.names, &block);
        assert!(
            out.refused.is_none() && out.reports.iter().all(|d| d.status == Status::Admitted),
            "{:?}",
            out.reports
        );
        let print = h.entry.printed();
        let built = super::entry::kernel_items(&h.entry.finish(&h.names));
        assert!(
            built.iter().any(|(name, ..)| name == "Main.f.@0"),
            "{places:?}: {built:?}"
        );
        let path = std::path::Path::new("/no/such/folder/Main.antt");
        let stack = antt_terms::StackBudget::UNLIMITED;
        let read = super::entry::at_tickets(path, &print.text, stack, None, &[]).expect("driven");
        assert_eq!(built, read.kernel, "{places:?}\n{}", print.text);
    }
}

/// Each of the three coercions is written by its own word.
#[test]
fn a_coercion_is_written_by_its_own_word() {
    let text = "\
data Box (A : Type 0) : A → Type 0 where
  box : (a : A) → Box A a

along : (A B : Type 0) (P : Prim.Path (Type 0) A B) (a : A) → Box A a → Box B (coe 0 1 (i. P i) a)
along A B P a x = coe 0 1 (i. Box (P i) (coe 0 i (j. P j) a)) x

formal : (A : Type 0) (a b : A) (p : Prim.Path A a b) → Box A a → Box A b
formal A a b p x = fcoe 0 1 (i. Box A (p i)) x

total : (A B : Type 0) (P : Prim.Path (Type 0) A B) (a : A) → Box A a → Box B (coe 0 1 (i. P i) a)
total A B P a x = tcoe 0 1 (i. Box (P i)) x
";
    let stack = antt_terms::StackBudget::UNLIMITED;
    let path = std::path::Path::new("Main.antt");
    let first = super::entry::printed(path, text, stack, None, false).expect("it is driven");
    assert!(
        first.statuses.iter().all(|(_, s)| *s == Status::Admitted),
        "{:?}",
        first.errors
    );
    for line in [
        "along A B P a x = coe 0 1 (i. Box (P i) (coe 0 i (j. P j) a)) x\n",
        "formal A a b p x = fcoe 0 1 (i. Box A (p i)) x\n",
        "total A B P a x = tcoe 0 1 (i. Box (P i)) x\n",
    ] {
        assert!(
            first.print.text.contains(line),
            "no {line:?} in\n{}",
            first.print.text
        );
    }
    reads_back(path, &first, true, stack, None)
        .unwrap_or_else(|(what, said)| panic!("{what}: {said}"));
}

/// In a pattern a text's `{_}` and `{?ℓ3}` are read as the pun `{x}`. They match no implicit argument, so the declaration is refused. Its print has them as they were
/// written, and reads back to the same refusal.
#[test]
fn a_brace_pattern_that_holds_no_name_is_printed_as_it_was_written() {
    let text = "\
data N : Type 0 where
  zero : N

data W : N → Type 0 where
  w : W zero

data C : Type 0 where
  mk : {y : N} → W y → C

f : {x : N} → W x → N
f {_} y = zero

g : C → N
g (mk {?ℓ3} y) = zero

h : C → N
h c = elim c [ mk {_} y ↦ zero ]
";
    let stack = antt_terms::StackBudget::UNLIMITED;
    let path = std::path::Path::new("Main.antt");
    let first = super::entry::printed(path, text, stack, None, false).expect("it is driven");
    assert!(!first.print.incomplete, "{}", first.print.text);
    for line in [
        "f {_} y = zero\n",
        "g (mk {?ℓ3} y) = zero\n",
        "h c = elim c [ mk {_} y ↦ zero ]\n",
    ] {
        assert!(
            first.print.text.contains(line),
            "no {line:?} in\n{}",
            first.print.text
        );
    }
    reads_back(path, &first, true, stack, None)
        .unwrap_or_else(|(what, said)| panic!("{what}: {said}"));
}

/// A host that makes a pattern of a written `_`'s variable gets the `_` pattern, in a clause and in a λ's tuple: the print has `_` and reads back.
#[test]
fn a_pattern_made_of_a_written_underscores_variable_prints_as_an_underscore() {
    use crate::build::{Blank, TuplePattern};
    let mut c = Citing::over("_ _", &[], &[]);
    let [one, two] =
        [0, 2].map(|at| Blank::at(&mut c.h.names, Span::new(at, at + 1)).expect("a blank"));
    // `t : Type 1 → Type 1`, `t _ = Type 0`
    let mut g = c.h.b.group(&[], &[]);
    let (dom, cod) = (g.universe(Level::num(1), AT), g.universe(Level::num(1), AT));
    let ty = arrow(&mut g, dom, cod);
    let lhs = Lhs::Patterns {
        pats: vec![ArgPat::explicit(Pat::var(one.var()))],
        head_parts: vec![AT],
    };
    let body = g.universe(Level::num(0), AT);
    g.clause(lhs, body, Vec::new(), AT);
    let name = c.h.names.given(&nm("t"), BY, AT).expect("a name");
    let out = (c.h.entry).submit(&c.h.names, &g.function(name, ty).expect("closes"));
    assert!(out.refused.is_none(), "{:?}", out.refused);
    // `u : Type 1 × Type 1 → Type 1`, `u = λ (_, y). y`
    c.h.define(("u", false), |h, g| {
        let y = Var::given(&mut h.names, &nm("y"), BY, AT).expect("a name");
        let parts = [(); 2].map(|()| Bind::Domain {
            kind: BinderKind::Explicit,
            ty: g.universe(Level::num(1), AT),
            marker: AT,
        });
        let (dom, cod) = (g.times(parts.into(), AT), g.universe(Level::num(1), AT));
        let pair = vec![TuplePattern::name(two.var()), TuplePattern::name(y)];
        let body = g.local(y, AT);
        (
            arrow(g, dom, cod),
            g.lam(vec![LamBind::Tuple(pair)], body, AT),
        )
    });
    // `w : Type 1 × Type 1 → Type 1`, `w = λ ((x, y) : Type 1 × Type 1). y`
    c.h.define(("w", false), |h, g| {
        let [x, y] = ["x", "y"].map(|n| Var::given(&mut h.names, &nm(n), BY, AT).expect("a name"));
        let [dom, ty] = [(); 2].map(|()| {
            let parts = [(); 2].map(|()| Bind::Domain {
                kind: BinderKind::Explicit,
                ty: g.universe(Level::num(1), AT),
                marker: AT,
            });
            g.times(parts.into(), AT)
        });
        let cod = g.universe(Level::num(1), AT);
        let parts = vec![TuplePattern::name(x), TuplePattern::name(y)];
        let body = g.local(y, AT);
        (
            arrow(g, dom, cod),
            g.lam(vec![LamBind::AnnotatedTuple(parts, ty)], body, AT),
        )
    });
    let print = c.printed();
    assert!(print.contains("t _ = Type 0\n"), "{print}");
    assert!(print.contains("u = λ (_, y). y\n"), "{print}");
    assert!(
        print.contains("w = λ ((x, y) : Type 1 × Type 1). y\n"),
        "{print}"
    );
}

/// A variable of a pattern is not spelled like a constructor that is in scope, which a text would read there.
#[test]
fn a_patterns_variable_is_not_spelled_like_a_constructor() {
    let mut h = Host::over("");
    let mut g = h.b.group(&[], &[]);
    let [n, zero] = ["N", "zero"].map(|name| h.names.given(&nm(name), BY, AT).expect("a name"));
    let own = g.sibling(n, AT);
    g.constructor_decl(&[zero], own);
    let ty = g.universe(Level::num(0), AT);
    let out = h
        .entry
        .submit(&h.names, &g.data(n, Vec::new(), ty).expect("closes"));
    let n = out.minted[0].1;
    let mut g = h.b.group(&[], &[]);
    let (dom, cod) = (g.global(n, AT), g.global(n, AT));
    let ty = arrow(&mut g, dom, cod);
    let x = Var::generated(&mut h.names, &nm("zero"), BY, AT).expect("a hint");
    let body = g.local(x, AT);
    let lhs = Lhs::Patterns {
        pats: vec![ArgPat::explicit(Pat::var(x))],
        head_parts: vec![AT],
    };
    g.clause(lhs, body, Vec::new(), AT);
    let name = h.names.given(&nm("same"), BY, AT).expect("a name");
    assert!(
        h.entry
            .submit(&h.names, &g.function(name, ty).expect("closes"))
            .refused
            .is_none()
    );
    let print = h.printed();
    assert!(
        print.text.contains("same zero' = zero'\n"),
        "{}",
        print.text
    );
}

/// What an author's words cite is respelled like anything else where names clash.
#[test]
fn what_an_authors_words_cite_is_respelled_like_anything_else() {
    const TEXT: &str = "x keep";
    let (x_at, keep_at) = (Span::new(0, 1), Span::new(2, 6));
    let mut h = Host::over(TEXT);
    let t = h.define(("T", false), |_, g| {
        (g.universe(Level::num(1), AT), g.universe(Level::num(0), AT))
    });
    let arrows = |g: &mut Group<'static>, n: usize| {
        let mut ty = g.global(t, AT);
        for _ in 0..n {
            let dom = g.global(t, AT);
            ty = arrow(g, dom, ty);
        }
        ty
    };
    let keep = h.define(("keep", false), |h, g| {
        let x = Var::generated(&mut h.names, &nm("y"), BY, AT).expect("a hint");
        let body = g.local(x, AT);
        (arrows(g, 1), g.lam(vec![LamBind::Name(x)], body, AT))
    });
    // of two binders of one spelling the bytes cite the inner (the outer is used before them), then the outer
    for (name, cites_inner) in [("inner", true), ("outer", false)] {
        h.define((name, false), |h, g| {
            let outer = Var::given(&mut h.names, &nm("x"), BY, AT).expect("a name");
            let inner = Var::given(&mut h.names, &nm("x"), BY, AT).expect("a name");
            let scope = GuestScope {
                locals: vec![(nm("x"), if cites_inner { inner } else { outer })],
                ..GuestScope::default()
            };
            let first = g.local(outer, AT);
            let f = g.global(keep, AT);
            let used = g.app(f, Argument::Explicit(first), AT);
            let read = h
                .entry
                .term(&mut h.names, g, x_at, &scope)
                .unwrap_or_else(|e| panic!("{e:?}"));
            let pair = g.let_(
                Let {
                    pat: LetBind::Name(
                        Var::generated(&mut h.names, &nm("u"), BY, AT).expect("a hint"),
                    ),
                    ty: None,
                    value: used,
                    body: read,
                },
                AT,
            );
            (
                arrows(g, 2),
                g.lam(vec![LamBind::Name(outer), LamBind::Name(inner)], pair, AT),
            )
        });
    }
    // a generated binder whose hint the bytes use for an item
    h.define(("item", false), |h, g| {
        let hinted = Var::generated(&mut h.names, &nm("keep"), BY, AT).expect("a hint");
        let scope = GuestScope {
            globals: vec![crate::scope::Import::lent(&nm("keep"), keep, None)],
            ..GuestScope::default()
        };
        let read = h
            .entry
            .term(&mut h.names, g, keep_at, &scope)
            .unwrap_or_else(|e| panic!("{e:?}"));
        (arrows(g, 2), g.lam(vec![LamBind::Name(hinted)], read, AT))
    });
    let print = h.printed();
    for line in [
        "inner = λ x x'. let u = keep x in x'\n",
        "outer = λ x x'. let u = keep x in x\n",
        "item = λ keep'. keep\n",
    ] {
        assert!(print.text.contains(line), "no {line:?} in\n{}", print.text);
    }
}

/// A check of antt's own that fails while a group is printed costs that group's print and nothing else: a line stands for it, the
/// failure is listed among what was caught, and the verdicts and the rest of the print are as they would be.
#[test]
fn a_fault_in_the_printer_costs_one_groups_print() {
    use crate::report::CaughtDuring;
    use crate::session::{Fault, FaultAt, with_planted_fault};
    let fault = Fault {
        declaration: "second".to_string(),
        at: FaultAt::Printing,
    };
    let (print, fin) = with_planted_fault(fault, || {
        let mut h = Host::over("");
        for name in ["first", "second", "third"] {
            h.define((name, false), |_, g| {
                (g.universe(Level::num(1), AT), g.universe(Level::num(0), AT))
            });
        }
        (h.entry.printed(), h.entry.finish(&h.names))
    });
    assert!(
        fin.report
            .decls
            .iter()
            .all(|d| d.status == Status::Admitted)
    );
    let caught: Vec<_> = (fin.report.caught.iter())
        .map(|c| (c.declaration.as_str(), c.during))
        .collect();
    assert_eq!(caught, [("second", CaughtDuring::PrintingWhatWasBuilt)]);
    assert_eq!(
        print.text,
        "abbrev pub first : Type 1\nfirst = Type 0\n\n\
         -- `second` is left out of this print (no verdict changes): antt's printer stopped; the report lists that among what was caught\n\n\
         abbrev pub third : Type 1\nthird = Type 0\n"
    );
}

/// A group that the session does not take leaves a line in the print, since later groups may cite its names.
#[test]
fn a_group_that_is_refused_leaves_a_line() {
    let mut h = Host::over("");
    // (a use of a variable that nothing binds)
    let mut g = h.b.group(&[], &[]);
    let loose = Var::given(&mut h.names, &nm("x"), BY, AT).expect("a name");
    let (ty, body) = (g.universe(Level::num(1), AT), g.local(loose, AT));
    g.clause(Lhs::Alias, body, Vec::new(), AT);
    let name = h.names.given(&nm("f"), BY, AT).expect("a name");
    let out = h
        .entry
        .submit(&h.names, &g.function(name, ty).expect("closes"));
    assert!(out.refused.is_some());
    let print = h.entry.printed();
    assert_eq!(
        print.text,
        "-- `f` is left out of this print (no verdict changes): it is malformed\n"
    );
}

/// `name : Type 1`, `name = Type 0`, under these blocks.
fn a_small_one(h: &mut Host, under: &[&crate::build::Module<'static>], name: &str) {
    h.define_under(under, (name, false), |_, g| {
        (g.universe(Level::num(1), AT), g.universe(Level::num(0), AT))
    });
}

/// A host's comment stands above the group that is submitted after it: a `--` line for each of its lines, those of a second call after those of the first, at the margin of the
/// group's own block. It sets nothing: the print is whole, reads back, and is as `antt fmt` lays it out.
#[test]
fn a_hosts_comment_stands_above_the_next_group() {
    let mut c = Citing::of(&[]);
    let (_, block) = c.block_over("A", BinderKind::Explicit);
    a_small_one(&mut c.h, &[], "a");
    let said = c.h.entry.comment("src/lib.rt:8:4\n\nof two calls");
    said.and(c.h.entry.comment("the second"))
        .expect("a reader sees all of it");
    a_small_one(&mut c.h, &[], "b");
    c.h.entry
        .comment("in a block")
        .expect("a reader sees all of it");
    a_small_one(&mut c.h, &[&block], "c");
    let print = c.printed();
    assert_eq!(
        print,
        "abbrev pub a : Type 1\na = Type 0\n\n\
         -- src/lib.rt:8:4\n--\n-- of two calls\n-- the second\nabbrev pub b : Type 1\nb = Type 0\n\n\
         mod _ (A : Type 1) where\n  -- in a block\n  abbrev pub c : Type 1\n  c = Type 0\n"
    );
    assert_eq!(lines_broken_anew(&print), print);
}

/// No blank line stands between a `use` line and an `open` line, or between two `open` lines. So none stands above a comment on such a line: `antt fmt` would take it out.
#[test]
fn a_comment_on_an_open_line_has_no_blank_line_above_it() {
    let mut c = Citing::of(&[("lib.Nat", NAT), ("lib.Ask", ASK)]);
    let one = UseLine {
        rename: Some(nm("one")),
        ..stated("lib.Ask.first")
    };
    c.headed(&[], &[stated("lib.Ask.Named"), one]);
    let (record, first) = (c.item("lib.Ask", "Named"), c.item("lib.Ask", "first"));
    for x in ["x", "y"] {
        let said = c.h.entry.comment(&format!("brings {x}"));
        said.expect("a reader sees all of it");
        let mut g = c.h.b.group(&[], &[]);
        let openee = g.global(first, AT);
        let opened = crate::build::Opened {
            field: c.h.names.given(&nm("ask"), BY, AT).expect("a name"),
            name: c.h.names.given(&nm(x), BY, AT).expect("a name"),
        };
        let line = g.open_record(record, openee, &[opened]).expect("closes");
        assert!(c.h.entry.submit(&c.h.names, &line).refused.is_none());
    }
    let print = c.printed();
    assert_eq!(
        print,
        "from lib.Ask use Named\nfrom lib.Ask use first as one\n-- brings x\nopen one use ask as x\n-- brings y\nopen one use ask as y\n"
    );
    assert_eq!(lines_broken_anew(&print), print);
}

/// The same holds of antt's own line above such a group, whether or not the host says anything. Here antt refuses the `open` line as it was built: what it opens is no `Named`.
#[test]
fn antts_own_line_on_an_open_line_has_no_blank_line_above_it() {
    let mut c = Citing::of(&[("lib.Nat", NAT), ("lib.Low", LOW), ("lib.Ask", ASK)]);
    c.headed(&[], &["lib.Ask.Named", "lib.Low.two"].map(stated));
    let (record, two) = (c.item("lib.Ask", "Named"), c.item("lib.Low", "two"));
    let mut g = c.h.b.group(&[], &[]);
    let openee = g.global(two, AT);
    let opened = crate::build::Opened {
        field: c.h.names.given(&nm("ask"), BY, AT).expect("a name"),
        name: c.h.names.given(&nm("x"), BY, AT).expect("a name"),
    };
    let line = g.open_record(record, openee, &[opened]).expect("closes");
    assert!(c.h.entry.submit(&c.h.names, &line).refused.is_none());
    let print = c.h.entry.printed().text;
    assert!(
        print.starts_with("from lib.Ask use Named\nfrom lib.Low use two\n-- antt refused"),
        "{print}"
    );
    assert!(print.ends_with("\nopen two use ask as x\n"), "{print}");
    assert_eq!(lines_broken_anew(&print), print);
}

/// Where the print has a line for a group and not the group, the host's comment stands above that line: for a group that the session does not take, and for one that the printer
/// leaves out. A comment that no group follows stands at the print's end, in no block.
#[test]
fn a_hosts_comment_is_not_lost_with_its_group() {
    let mut c = Citing::of(&[]);
    let (_, block) = c.block_over("A", BinderKind::Explicit);
    a_small_one(&mut c.h, &[&block], "a");
    let h = &mut c.h;
    // (a use of a variable that nothing binds)
    h.entry
        .comment("of what is not taken")
        .expect("a reader sees all of it");
    let mut g = h.b.group(&[], &[]);
    let loose = Var::given(&mut h.names, &nm("x"), BY, AT).expect("a name");
    let (ty, body) = (g.universe(Level::num(1), AT), g.local(loose, AT));
    g.clause(Lhs::Alias, body, Vec::new(), AT);
    let name = h.names.given(&nm("loose"), BY, AT).expect("a name");
    let out = (h.entry).submit(&h.names, &g.function(name, ty).expect("closes"));
    assert!(out.refused.is_some());
    // (a label that a label hides)
    h.entry
        .comment("of what is left out")
        .expect("a reader sees all of it");
    let mut g = h.b.group(&[], &[]);
    let [outer, inner] =
        [(); 2].map(|()| Var::given(&mut h.names, &nm("B"), BY, AT).expect("a name"));
    let implicit = |g: &mut Group<'static>, name| Bind::Named {
        name,
        kind: BinderKind::Implicit,
        ty: g.universe(Level::num(0), AT),
    };
    let (dom, cod) = (g.local(outer, AT), g.local(outer, AT));
    let cod = arrow(&mut g, dom, cod);
    let binders = vec![implicit(&mut g, outer), implicit(&mut g, inner)];
    let ty = g.pi(binders, cod, AT);
    let x = Var::given(&mut h.names, &nm("x"), BY, AT).expect("a name");
    let body = g.local(x, AT);
    let body = g.lam(vec![LamBind::Name(x)], body, AT);
    g.clause(Lhs::Alias, body, Vec::new(), AT);
    let name = h.names.given(&nm("f"), BY, AT).expect("a name");
    (h.entry).submit(&h.names, &g.function(name, ty).expect("closes"));
    h.entry
        .comment("after all")
        .expect("a reader sees all of it");
    let print = h.entry.printed();
    assert_eq!(
        print.text,
        format!(
            "mod _ (A : Type 1) where\n  abbrev pub a : Type 1\n  a = Type 0\n\n\
             -- of what is not taken\n-- `loose` is left out of this print (no verdict changes): it is malformed\n\n\
             -- of what is left out\n{}\n-- after all\n",
            hidden("B")
        )
    );
}

/// A comment with a character that no text of antt's may hold, in a comment either, would cost the whole print its reading. It is refused at the call, in an entry that prints and
/// in one that does not, and nothing of it is kept.
#[test]
fn a_comment_that_no_text_may_hold_is_refused() {
    for prints in [true, false] {
        let mut h = Host::over("");
        if !prints {
            let opts = CheckOptions::on(antt_terms::StackBudget::UNLIMITED);
            h.entry = Entry::open("Main", &[], &mut NoModules, opts).expect("opens");
            h.b = h.entry.builder();
        }
        let refused = h.entry.comment("seen\n\tand not").expect_err("a tab");
        assert_eq!(
            refused.message.finding(),
            "no print could be read with this comment in it: tab character (U+0009): write spaces"
        );
        a_small_one(&mut h, &[], "a");
        if prints {
            assert_eq!(h.printed().text, "abbrev pub a : Type 1\na = Type 0\n");
        }
    }
}

/// What no grammar of antt's writes the builder refuses, as it refuses a λ with no binder: so whatever is built can be printed.
#[test]
fn what_no_grammar_writes_is_a_misuse() {
    type Shape = fn(&mut Host, &mut Group<'static>) -> Node;
    fn zero(g: &mut Group<'static>) -> Node {
        g.universe(Level::num(0), AT)
    }
    fn x(h: &mut Host) -> Var<'static> {
        Var::given(&mut h.names, &nm("x"), BY, AT).expect("a name")
    }
    let shapes: [(&str, Shape); 10] = [
        ("level arguments with no level", |_, g| {
            let f = zero(g);
            g.app(f, Argument::Levels(Vec::new()), AT)
        }),
        ("`unfold … in` with nothing to unfold", |_, g| {
            let body = zero(g);
            g.unfold_in(Vec::new(), body, AT)
        }),
        (
            "an `elim` with a motive and nothing that it eliminates",
            |_, g| {
                let motive = zero(g);
                g.elim(None, vec![motive], Vec::new(), AT)
            },
        ),
        ("a hole with both a name and contents", |h, g| {
            let (name, contents) = (h.names.given(&nm("h"), BY, AT).expect("a name"), zero(g));
            g.hole(Some(name), Some(contents), AT)
        }),
        ("fewer than two components", |_, g| g.tuple(Vec::new(), AT)),
        ("fewer than two components", |_, g| {
            let one = zero(g);
            g.tuple(vec![one], AT)
        }),
        ("fewer than two components", |h, g| {
            let (one, body) = (TuplePattern::name(x(h)), zero(g));
            g.lam(vec![LamBind::Tuple(vec![one])], body, AT)
        }),
        ("fewer than two components", |h, g| {
            let (one, ty, body) = (TuplePattern::name(x(h)), zero(g), zero(g));
            g.lam(vec![LamBind::AnnotatedTuple(vec![one], ty)], body, AT)
        }),
        ("fewer than two components", |h, g| {
            let parts = Let {
                pat: LetBind::Tuple(vec![TuplePattern::name(x(h))]),
                ty: None,
                value: zero(g),
                body: zero(g),
            };
            g.let_(parts, AT)
        }),
        ("fewer than two components", |h, g| {
            let inner = g.tuple_tuple(vec![TuplePattern::name(x(h))], AT);
            let (outer, body) = (vec![inner, TuplePattern::name(x(h))], zero(g));
            g.lam(vec![LamBind::Tuple(outer)], body, AT)
        }),
    ];
    let mut h = Host::over("");
    let said = |built: Result<Built<'static>, Misuse>| built.expect_err("a misuse").to_string();
    for (words, shape) in shapes {
        let mut g = h.b.group(&[], &[]);
        let (ty, body) = (g.universe(Level::num(1), AT), shape(&mut h, &mut g));
        g.clause(Lhs::Alias, body, Vec::new(), AT);
        let name = h.names.given(&nm("f"), BY, AT).expect("a name");
        let said = said(g.function(name, ty));
        assert!(said.contains(words), "{words}: {said}");
    }
    // a pattern of a clause
    let mut g = h.b.group(&[], &[]);
    let one = g.pat_tuple(vec![Pat::var(x(&mut h))], AT);
    let lhs = Lhs::Patterns {
        pats: vec![ArgPat::explicit(one)],
        head_parts: vec![AT],
    };
    let (ty, body) = (zero(&mut g), zero(&mut g));
    g.clause(lhs, body, Vec::new(), AT);
    let name = h.names.given(&nm("f"), BY, AT).expect("a name");
    assert!(said(g.function(name, ty)).contains("fewer than two components"));
}

/// A front end may open a value in which a hole stands; antt's parser refuses a hole's token there, and the whole text with it. So the line is left out of the print, and what stands around it
/// is printed and reads back.
#[test]
fn an_open_line_with_a_hole_in_its_value_is_left_out() {
    const REC: &str = "pub data ℕ : Type 0 where\n  zero : ℕ\n\npub record R : Type 0 where\n  pub f : ℕ\n\nabbrev pub mk : ℕ → R\nmk n = record { f = n }\n";
    let mut c = Citing::of(&[("lib.R", REC)]);
    let [nat, rec, mk] = ["ℕ", "R", "mk"].map(|name| c.item("lib.R", name));
    c.h.define(("before", false), |_, g| {
        (g.universe(Level::num(0), AT), g.global(nat, AT))
    });
    let mut g = c.h.b.group(&[], &[]);
    let (head, hole) = (g.global(mk, AT), g.hole(None, None, AT));
    let value = g.app(head, Argument::Explicit(hole), AT);
    let field = c.h.names.given(&nm("f"), BY, AT).expect("a name");
    let built = g.open_record(rec, value, &[field.into()]).expect("closes");
    assert!((c.h.entry).submit(&c.h.names, &built).refused.is_none());
    c.h.define(("after", false), |_, g| {
        (g.universe(Level::num(0), AT), g.global(nat, AT))
    });
    let print = c.h.entry.printed();
    let line = "-- `f` is left out of this print (no verdict changes): a hole stands in the value that it opens, which a front end can build and no text can write\n";
    assert!(
        print.text.contains(line) && print.incomplete,
        "{}",
        print.text
    );
    assert!(
        print.text.contains("before = R.ℕ\n") && print.text.ends_with("after = R.ℕ\n"),
        "{}",
        print.text
    );
    assert_eq!(print.read_otherwise, Vec::new(), "{}", print.text);
}

/// A level that is raised by more than a numeral of a text can say: the lexer refuses such a numeral, and the whole text with it. The group, which the kernel's bound on levels has refused, is left
/// out, and what stands around it is printed.
#[test]
fn a_level_past_the_grammar_costs_its_group_alone() {
    let mut c = Citing::of(&[]);
    c.h.define(("before", false), |_, g| {
        (g.universe(Level::num(1), AT), g.universe(Level::num(0), AT))
    });
    let mut g = c.h.b.group(&[], &[]);
    let far = g.level_plus(Level::num(0), 1 << 33, AT);
    let (ty, body) = (g.universe(far, AT), g.universe(Level::num(0), AT));
    g.clause(Lhs::Alias, body, Vec::new(), AT);
    let name = c.h.names.given(&nm("far"), BY, AT).expect("a name");
    let out = (c.h.entry).submit(&c.h.names, &g.function(name, ty).expect("closes"));
    assert!(
        out.refused.is_none() && out.reports[0].status == Status::Rejected,
        "{:?}",
        out.reports
    );
    let print = c.h.entry.printed();
    let line = "-- `far` is left out of this print (no verdict changes): a level in it is raised by more than a numeral of a text can say\n";
    assert!(
        print.text.ends_with(line) && print.text.contains("before = Type 0\n"),
        "{}",
        print.text
    );
    assert_eq!(print.read_otherwise, Vec::new(), "{}", print.text);
}

/// Two things that a host may say in more ways than a text are said in the text's way: a clause with an empty list of patterns is `f = e`, and a definition that is named twice for one
/// `unfolding` line, or after one `unfold`, stands there once. Both print, and read back to the same kernel items. And a `mutual` block of none is kept out of the print.
#[test]
fn what_a_text_says_in_one_way_is_built_in_that_way() {
    let mut c = Citing::of(&[]);
    let define = |c: &mut Citing, name: &str, unfolds: Option<GlobalId>| {
        let mut g = c.h.b.group(&[], &[]);
        let ty = g.universe(Level::num(1), AT);
        let body = match unfolds {
            Some(a) => {
                let body = g.global(a, AT);
                g.unfold_in(vec![(AT, a), (AT, a)], body, AT)
            }
            None => g.universe(Level::num(0), AT),
        };
        let lhs = Lhs::Patterns {
            pats: Vec::new(),
            head_parts: vec![AT],
        };
        g.clause(lhs, body, Vec::new(), AT);
        g.set_abstract();
        for a in unfolds.iter().chain(&unfolds) {
            g.unfold(*a, AT);
        }
        let name = c.h.names.given(&nm(name), BY, AT).expect("a name");
        let out = (c.h.entry).submit(&c.h.names, &g.function(name, ty).expect("closes"));
        assert_eq!(
            out.reports[0].status,
            Status::Admitted,
            "{:?}",
            out.reports[0].errors
        );
        out.minted[0].1
    };
    let a = define(&mut c, "a", None);
    define(&mut c, "b", Some(a));
    // (a `mutual` block of none declares nothing, and `mutual` with nothing under it is no text: the print has nothing for it)
    let none = crate::build::mutual(&[], Vec::new(), false).expect("a block");
    assert!((c.h.entry).submit(&c.h.names, &none).refused.is_none());
    let print = c.printed();
    assert!(
        print.contains("\na = Type 0\n") && print.contains("unfolding a\nb = unfold a in a\n"),
        "{print}"
    );
}

/// What the walk takes for granted of a group, and the builder lets through, the session refuses as malformed.
#[test]
fn what_the_walk_takes_for_granted_is_checked_at_submit() {
    fn given(h: &mut Host, name: &str) -> NameRef<'static> {
        h.names.given(&nm(name), BY, AT).expect("a name")
    }
    fn said(h: &mut Host, built: Result<Built<'static>, Misuse>) -> String {
        match built {
            Err(misuse) => misuse.to_string(),
            Ok(built) => {
                let refused = h.entry.submit(&h.names, &built).refused;
                refused.map_or("taken".to_string(), |e| e.message.finding())
            }
        }
    }
    let mut h = Host::over("");
    // record R : Type 1 where f : Type 0
    let mut g = h.b.group(&[], &[]);
    let (r, f) = (given(&mut h, "R"), given(&mut h, "f"));
    let ty = g.universe(Level::num(0), AT);
    g.field_decl(Var::of(&h.names, f), ty, None);
    let ty = g.universe(Level::num(1), AT);
    let built = g.record(r, Vec::new(), ty).expect("closes");
    let record = h.entry.submit(&h.names, &built).minted[0].1;
    // a field mentioned as a declaration of the group
    let mut g = h.b.group(&[], &[]);
    let [s, a, b] = ["S", "a", "b"].map(|name| given(&mut h, name));
    let ty = g.universe(Level::num(0), AT);
    g.field_decl(Var::of(&h.names, a), ty, None);
    let ty = g.sibling(a, AT);
    g.field_decl(Var::of(&h.names, b), ty, None);
    let ty = g.universe(Level::num(1), AT);
    let told = said(&mut h, g.record(s, Vec::new(), ty));
    assert!(told.contains("is a field of the record"), "{told}");
    // a `where`-function mentioned in the signature, and as a declaration of the group outside its own clauses
    for (in_signature, refusal) in [
        (true, "is not in scope in the signature"),
        (false, "outside its own clauses"),
    ] {
        let w = given(&mut h, "w");
        let mut helper = h.b.group(&[], &[]);
        let body = helper.universe(Level::num(0), AT);
        helper.clause(Lhs::Alias, body, Vec::new(), AT);
        let ty = helper.universe(Level::num(1), AT);
        let helper = helper.where_function(w, ty).expect("closes");
        let mut g = h.b.group(&[], &[]);
        let (ty, body) = match in_signature {
            true => (g.where_ref(w, AT), g.universe(Level::num(0), AT)),
            false => (g.universe(Level::num(1), AT), g.sibling(w, AT)),
        };
        g.clause(Lhs::Alias, body, vec![helper], AT);
        let name = given(&mut h, "uses");
        let told = said(&mut h, g.function(name, ty));
        assert!(told.contains(refusal), "{told}");
    }
    // a `ruleset` and an `open` with a level parameter of their own
    for open in [false, true] {
        let (level, name) = (
            given(&mut h, "ℓ"),
            given(&mut h, if open { "f" } else { "rules" }),
        );
        let mut g = h.b.group(&[level], &[]);
        let of = g.global(record, AT);
        let built = match open {
            true => g.open_record(record, of, &[name.into()]),
            false => g.ruleset(name, of),
        };
        let told = said(&mut h, built);
        assert!(told.contains("level parameters of its own"), "{told}");
    }
}

/// A reader takes a bare name for a part of an operator as soon as any name in scope is shaped like an operator's and has that
/// part, with a fixity or without: the group's own name too, while its clauses are read. So no binder is spelled so, and an item
/// that is spelled so stands in parentheses where it heads a term.
#[test]
fn parts_of_operators_are_counted_as_a_reader_counts_them() {
    let mut h = Host::over("");
    let t = h.define(("T", false), |_, g| {
        (g.universe(Level::num(1), AT), g.universe(Level::num(0), AT))
    });
    let endo = |g: &mut Group<'static>| {
        let (a, b) = (g.global(t, AT), g.global(t, AT));
        arrow(g, a, b)
    };
    let list = h.define(("list", false), |_, g| {
        (g.universe(Level::num(1), AT), g.global(t, AT))
    });
    // its own name has the part `list`, which its binder is spelled like
    h.define(("map◌list", false), |h, g| {
        let x = Var::given(&mut h.names, &nm("list"), BY, AT).expect("a name");
        let body = g.local(x, AT);
        (endo(g), g.lam(vec![LamBind::Name(x)], body, AT))
    });
    // from here on the item `list` is written in parentheses where it heads a term
    h.define(("uses", false), |_, g| {
        (g.universe(Level::num(1), AT), g.global(list, AT))
    });
    // a binder that is shaped like an operator's name, and a binder under it that is spelled like its part
    h.define(("under", false), |h, g| {
        let outer = Var::given(&mut h.names, &nm("◌x"), BY, AT).expect("a name");
        let inner = Var::given(&mut h.names, &nm("x"), BY, AT).expect("a name");
        let body = g.local(inner, AT);
        let (a, cod) = (g.global(t, AT), endo(g));
        (
            arrow(g, a, cod),
            g.lam(vec![LamBind::Name(outer), LamBind::Name(inner)], body, AT),
        )
    });
    let print = h.printed();
    for line in [
        "map◌list = λ list'. list'\n",
        "uses = (list)\n",
        "under = λ ◌x x'. x'\n",
    ] {
        assert!(print.text.contains(line), "no {line:?} in\n{}", print.text);
    }
}

/// Where a name only binds, a text refuses or reads otherwise one that the group declares, and one list binds no name twice.
#[test]
fn binders_that_a_text_would_refuse_are_respelled() {
    let mut h = Host::over("");
    let t = h.define(("T", false), |_, g| {
        (g.universe(Level::num(1), AT), g.universe(Level::num(0), AT))
    });
    // a variable of a clause's pattern that is spelled like the function
    let mut g = h.b.group(&[], &[]);
    let (dom, cod) = (g.global(t, AT), g.global(t, AT));
    let ty = arrow(&mut g, dom, cod);
    let x = Var::given(&mut h.names, &nm("same"), BY, AT).expect("a name");
    let body = g.local(x, AT);
    let lhs = Lhs::Patterns {
        pats: vec![ArgPat::explicit(Pat::var(x))],
        head_parts: vec![AT],
    };
    g.clause(lhs, body, Vec::new(), AT);
    let name = h.names.given(&nm("same"), BY, AT).expect("a name");
    assert!(
        h.entry
            .submit(&h.names, &g.function(name, ty).expect("closes"))
            .refused
            .is_none()
    );
    // one hint twice in the tuple pattern of a `let`
    h.define(("second", false), |h, g| {
        let [a, b] =
            [(); 2].map(|()| Var::generated(&mut h.names, &nm("t"), BY, AT).expect("a hint"));
        let p = Var::given(&mut h.names, &nm("p"), BY, AT).expect("a name");
        let (value, body) = (g.local(p, AT), g.local(b, AT));
        let pat = LetBind::Tuple(vec![TuplePattern::name(a), TuplePattern::name(b)]);
        let parts = Let {
            pat,
            ty: None,
            value,
            body,
        };
        let body = g.let_(parts, AT);
        let component = |g: &mut Group<'static>| Bind::Domain {
            kind: BinderKind::Explicit,
            ty: g.global(t, AT),
            marker: AT,
        };
        let components = vec![component(g), component(g)];
        let (dom, cod) = (g.times(components, AT), g.global(t, AT));
        (arrow(g, dom, cod), g.lam(vec![LamBind::Name(p)], body, AT))
    });
    let print = h.printed();
    for line in [
        "same same' = same'\n",
        "second = λ p. let (t, t') = p in t'\n",
    ] {
        assert!(print.text.contains(line), "no {line:?} in\n{}", print.text);
    }
}

/// `data Bit : Type 0 where o i : Bit`: the type and its two constructors.
fn bits(h: &mut Host) -> [GlobalId; 3] {
    let mut g = h.b.group(&[], &[]);
    let [bit, o, i] =
        ["Bit", "o", "i"].map(|name| h.names.given(&nm(name), BY, AT).expect("a name"));
    let own = g.sibling(bit, AT);
    g.constructor_decl(&[o, i], own);
    let ty = g.universe(Level::num(0), AT);
    let data = g.data(bit, Vec::new(), ty).expect("closes");
    let minted = h.entry.submit(&h.names, &data).minted;
    [0, 1, 2].map(|k| minted[k].1)
}

/// `name : Bit → Bit` with the one clause `name pattern = body`.
fn on_a_bit(
    h: &mut Host,
    (name, bit): (&str, GlobalId),
    clause: impl FnOnce(&mut Host, &mut Group<'static>) -> (Pat<'static>, Node),
) -> crate::session::entry::Submitted<'static> {
    let mut g = h.b.group(&[], &[]);
    let (dom, cod) = (g.global(bit, AT), g.global(bit, AT));
    let ty = arrow(&mut g, dom, cod);
    let (pattern, body) = clause(h, &mut g);
    let lhs = Lhs::Patterns {
        pats: vec![ArgPat::explicit(pattern)],
        head_parts: vec![AT],
    };
    g.clause(lhs, body, Vec::new(), AT);
    let name = h.names.given(&nm(name), BY, AT).expect("a name");
    (h.entry).submit(&h.names, &g.function(name, ty).expect("closes"))
}

/// In a pattern a text reads a name that is marked `pattern` as it reads a constructor's.
#[test]
fn a_variable_that_is_spelled_like_a_marked_name_of_the_module_is_respelled() {
    let mut h = Host::over("");
    let [bit, o, _] = bits(&mut h);
    h.define(("Off", false), |_, g| {
        g.set_pattern();
        (g.global(bit, AT), g.constructor_ref(vec![o], AT))
    });
    on_a_bit(&mut h, ("same", bit), |h, g| {
        let x = Var::given(&mut h.names, &nm("Off"), BY, AT).expect("a name");
        (Pat::var(x), g.local(x, AT))
    });
    let print = h.printed();
    assert!(print.text.contains("same Off' = Off'\n"), "{}", print.text);
}

/// What matches on a definition that was refused rests on it, whoever refused it. Where the group is handed over its mark stays, so a term that antt reads matches on the name and does not bind it.
#[test]
fn what_matches_on_a_definition_that_was_refused_is_skipped() {
    const TEXT: &str = "elim [ i ↦ i | Off ↦ i ]";
    for by in ["the front end", "the front end, with the group", "antt"] {
        let mut h = Host::over(TEXT);
        let [bit, o, i] = bits(&mut h);
        let mut g = h.b.group(&[], &[]);
        g.set_pattern();
        let name = h.names.given(&nm("Off"), BY, AT).expect("a name");
        let declared = [crate::session::entry::Declared {
            name,
            kind: crate::session::entry::DeclaredKind::Def,
            fixity: None,
            private: false,
        }];
        let err = crate::scope::ScopeError {
            span: AT,
            message: "the front end's own refusal".to_string().into(),
            kind: crate::scope::ScopeErrorKind::Scope,
        };
        let out = match by {
            "the front end" => h.entry.submit_refused(&h.names, &declared, err),
            "antt" => {
                // (it cites a row that the session does not have)
                let (ty, body) = (g.global(bit, AT), g.global(GlobalId(u32::MAX), AT));
                g.clause(Lhs::Alias, body, Vec::new(), AT);
                (h.entry).submit(&h.names, &g.function(name, ty).expect("closes"))
            }
            _ => (h.entry).submit_refused_group(&h.names, &g, &declared, err),
        };
        let off = out.minted[0].1;
        let built = on_a_bit(&mut h, ("built", bit), |_, g| {
            let pattern = g.pat_con(PatHead::Def(off), Vec::new(), AT);
            (pattern, g.constructor_ref(vec![o], AT))
        });
        assert!(built.refused.is_none(), "{by}: {:?}", built.refused);
        assert_eq!(built.reports[0].status, Status::Skipped, "{by}");
        if by == "the front end" {
            continue;
        }
        let mut g = h.b.group(&[], &[]);
        let (dom, cod) = (g.global(bit, AT), g.global(bit, AT));
        let ty = arrow(&mut g, dom, cod);
        let scope = GuestScope {
            globals: [("i", i), ("Off", off)]
                .map(|(name, row)| crate::scope::Import::lent(&nm(name), row, None))
                .into(),
            ..GuestScope::default()
        };
        let words = Span::new(0, TEXT.len());
        let body = (h.entry.term(&mut h.names, &mut g, words, &scope)).expect("it scopes");
        g.clause(Lhs::Alias, body, Vec::new(), AT);
        let name = h.names.given(&nm("written"), BY, AT).expect("a name");
        let written = (h.entry).submit(&h.names, &g.function(name, ty).expect("closes"));
        assert_eq!(written.reports[0].status, Status::Skipped, "{by}");
    }
}

/// No text gives an inner `mod _` block or a data type a parameter that is spelled like a parameter of a block around it, whether or not anything mentions the outer
/// one: they join in one telescope (`Scoper::check_not_module_param`). The later one is respelled.
#[test]
fn a_parameter_that_is_spelled_like_one_of_a_block_around_it_is_respelled() {
    let mut c = Citing::of(&[]);
    let (_, outer) = c.block_over("r", BinderKind::Explicit);
    let (r, inner) = c.block_over("r", BinderKind::Explicit);
    // (nothing under the inner block mentions the outer one's `r`)
    c.h.define_under(&[&outer, &inner], ("keep", false), |_, g| {
        (g.universe(Level::num(1), AT), g.local(r, AT))
    });
    // `data D (r : Type 1) : Type 1`, under the outer block alone
    let mut g = c.h.b.group(&[], &[&outer]);
    let param = Bind::Named {
        name: Var::given(&mut c.h.names, &nm("r"), BY, AT).expect("a name"),
        kind: BinderKind::Explicit,
        ty: g.universe(Level::num(1), AT),
    };
    let ty = g.universe(Level::num(1), AT);
    let name = c.h.names.given(&nm("D"), BY, AT).expect("a name");
    let built = g.data(name, vec![param], ty).expect("closes");
    let out = c.h.entry.submit(&c.h.names, &built);
    assert!(out.refused.is_none(), "{:?}", out.refused);
    let print = c.printed();
    for line in [
        "mod _ (r : Type 1) where\n  mod _ (r' : Type 1) where\n",
        "    keep = r'\n",
        "  pub data D (r' : Type 1) : Type 1 where\n",
    ] {
        assert!(print.contains(line), "no {line:?} in\n{print}");
    }
}

/// Where the later of the two is implicit, so that text finds it by its spelling and it cannot be respelled, the outer block's is, by a further walk over the module.
#[test]
fn a_blocks_parameter_gives_way_to_a_label_that_would_join_it_in_one_telescope() {
    let mut c = Citing::of(&[]);
    let (outer_r, outer) = c.block_over("r", BinderKind::Explicit);
    c.h.define_under(&[&outer], ("first", false), |_, g| {
        (g.universe(Level::num(1), AT), g.local(outer_r, AT))
    });
    let (r, inner) = c.block_over("r", BinderKind::Implicit);
    c.keep_over(&[&outer, &inner], &[r]);
    let print = c.printed();
    for line in [
        "mod _ (r' : Type 1) where\n",
        "  first = r'\n",
        "  mod _ {r : Type 1} where\n",
        "    abbrev pub keep : r → r\n",
    ] {
        assert!(print.contains(line), "no {line:?} in\n{print}");
    }
}

/// The walk that finds such a clash goes on, for what it notes: the further walk keeps clear of a spelling that stands deeper in the module, and the print's own `use` lines
/// are chosen for what stands under the inner block too.
#[test]
fn the_walk_goes_on_under_a_header_whose_clash_a_further_walk_mends() {
    let mut c = Citing::of(&[]);
    let (a, first) = c.block_over("r", BinderKind::Explicit);
    let (b, second) = c.block_over("r", BinderKind::Implicit);
    let (d, third) = c.block_over("r'", BinderKind::Implicit);
    c.keep_over(&[&first, &second, &third], &[a, b, d]);
    let print = c.printed();
    let headers =
        "mod _ (r'' : Type 1) where\n  mod _ {r : Type 1} where\n    mod _ {r' : Type 1} where\n";
    assert!(print.contains(headers), "{print}");
    // `keep : r → A`, `keep = λ x. nil`, where the type decides between two constructors `nil`
    let mut c = Citing::of(&[("lib.A", LA), ("lib.B", LB)]);
    let (ty, nils) = (
        c.item("lib.A", "A"),
        ["lib.A", "lib.B"].map(|m| c.item(m, "nil")),
    );
    let (_, outer) = c.block_over("r", BinderKind::Explicit);
    let (r, inner) = c.block_over("r", BinderKind::Implicit);
    c.h.define_under(&[&outer, &inner], ("keep", false), |h, g| {
        let x = Var::given(&mut h.names, &nm("x"), BY, AT).expect("a name");
        let (dom, cod) = (g.local(r, AT), g.global(ty, AT));
        let body = g.constructor_ref(nils.to_vec(), AT);
        (arrow(g, dom, cod), g.lam(vec![LamBind::Name(x)], body, AT))
    });
    let print = c.printed();
    assert!(print.contains("    keep = λ x. nil\n"), "{print}");
}

/// Neither can be respelled: both are implicit. The inner block's header is left out, and what stands under it, under a line that says what to do.
#[test]
fn two_labels_that_would_join_in_one_telescope_cost_the_group_its_print() {
    let mut c = Citing::of(&[]);
    let (outer_r, outer) = c.block_over("r", BinderKind::Implicit);
    let (r, inner) = c.block_over("r", BinderKind::Implicit);
    c.keep_over(&[&outer, &inner], &[outer_r, r]);
    let print = c.h.entry.printed();
    assert!(print.incomplete, "{}", print.text);
    let why = "both it and a `mod _` block around it have an implicit parameter `r`: rename one where it is built";
    assert!(print.text.contains(why), "{}", print.text);
    assert!(!print.text.contains("keep ="), "{}", print.text);
}

/// No text declares a name that a parameter of a block around it has, whether or not anything mentions the parameter: the parameter gives way.
#[test]
fn a_blocks_parameter_gives_way_to_a_declaration_of_its_spelling() {
    let mut c = Citing::of(&[]);
    let (_, outer) = c.block_over("r", BinderKind::Explicit);
    // `data D : Type 0 where r : D`
    let mut g = c.h.b.group(&[], &[&outer]);
    let [d, r] = ["D", "r"].map(|n| c.h.names.given(&nm(n), BY, AT).expect("a name"));
    let of = g.sibling(d, AT);
    g.constructor_decl(&[r], of);
    let ty = g.universe(Level::num(0), AT);
    let out = (c.h.entry).submit(&c.h.names, &g.data(d, Vec::new(), ty).expect("closes"));
    assert!(out.refused.is_none(), "{:?}", out.refused);
    let print = c.printed();
    assert!(print.contains("mod _ (r' : Type 1) where\n"), "{print}");
    assert!(print.contains("    r : D\n"), "{print}");
}

/// The kernel's item for a record holds its parameters' names, with those of the blocks around it. So a record under a block whose parameter the print respells reads back as
/// another item, which no reader of the text sees: a line above it says so, and the print is marked as lacking something.
#[test]
fn a_record_whose_parameter_is_respelled_is_said_to_read_back_as_another() {
    let mut c = Citing::of(&[]);
    let (_, outer) = c.block_over("r", BinderKind::Explicit);
    let (r, inner) = c.block_over("r", BinderKind::Implicit);
    c.keep_over(&[&outer, &inner], &[r]);
    // `record R : Type 1 where f : Type 0`, under the outer block alone
    let mut g = c.h.b.group(&[], &[&outer]);
    let f = Var::given(&mut c.h.names, &nm("f"), BY, AT).expect("a name");
    let ty = g.universe(Level::num(0), AT);
    g.field_decl(f, ty, None);
    let ty = g.universe(Level::num(1), AT);
    let name = c.h.names.given(&nm("R"), BY, AT).expect("a name");
    let out = (c.h.entry).submit(&c.h.names, &g.record(name, Vec::new(), ty).expect("closes"));
    assert!(out.refused.is_none(), "{:?}", out.refused);
    let print = c.h.entry.printed();
    let said = "  -- `R` reads back as another kernel item than was built (no verdict changes): this print writes `r` as `r'`, and a record's item holds its parameters' names, those of the `mod _` blocks around it too. To keep the item, rename them where they are built.\n  pub record R : Type 1 where\n";
    assert!(print.text.contains(said), "{}", print.text);
    assert!(print.incomplete, "{}", print.text);
    // so too for a parameter of the record's own: `record S {ℓ} (ℓ : Type 0) : Type 0`, whose parameter no text may spell like the level
    let mut c = Citing::of(&[]);
    let level = c.h.names.given(&nm("ℓ"), BY, AT).expect("a name");
    let mut g = c.h.b.group(&[level], &[]);
    let param = Bind::Named {
        name: Var::given(&mut c.h.names, &nm("ℓ"), BY, AT).expect("a name"),
        kind: BinderKind::Explicit,
        ty: g.universe(Level::num(0), AT),
    };
    let ty = g.universe(Level::num(0), AT);
    let name = c.h.names.given(&nm("S"), BY, AT).expect("a name");
    let out = (c.h.entry).submit(
        &c.h.names,
        &g.record(name, vec![param], ty).expect("closes"),
    );
    assert!(out.refused.is_none(), "{:?}", out.refused);
    let print = c.h.entry.printed();
    let said = "-- `S` reads back as another kernel item than was built (no verdict changes): this print writes `ℓ` as `ℓ'`,";
    assert!(print.text.contains(said), "{}", print.text);
    assert!(print.incomplete, "{}", print.text);
}

/// Where each parameter keeps its name, a record's own and a block's, nothing is said, and the record reads back to the same kernel item.
#[test]
fn a_record_whose_parameters_keep_their_names_reads_back_to_the_same_item() {
    let mut c = Citing::of(&[]);
    let (_, outer) = c.block_over("r", BinderKind::Explicit);
    // `record R (x : Type 0) : Type 0 where f : x`
    let mut g = c.h.b.group(&[], &[&outer]);
    let [x, f] = ["x", "f"].map(|n| Var::given(&mut c.h.names, &nm(n), BY, AT).expect("a name"));
    let param = Bind::Named {
        name: x,
        kind: BinderKind::Explicit,
        ty: g.universe(Level::num(0), AT),
    };
    let ty = g.local(x, AT);
    g.field_decl(f, ty, None);
    let ty = g.universe(Level::num(0), AT);
    let name = c.h.names.given(&nm("R"), BY, AT).expect("a name");
    let out = (c.h.entry).submit(
        &c.h.names,
        &g.record(name, vec![param], ty).expect("closes"),
    );
    assert!(out.refused.is_none(), "{:?}", out.refused);
    let print = c.printed();
    assert!(
        print.contains("  pub record R (x : Type 0) : Type 0 where\n"),
        "{print}"
    );
    assert!(!print.contains("reads back as another"), "{print}");
}

impl Citing {
    /// `mod _ (name : Type 1) where`, or `{name : Type 1}`: the variable, and the block.
    fn block_over(
        &mut self,
        name: &str,
        kind: BinderKind,
    ) -> (Var<'static>, crate::build::Module<'static>) {
        let mut header = self.h.b.module_group(&[]);
        let name = Var::given(&mut self.h.names, &nm(name), BY, AT).expect("a name");
        let ty = header.universe(Level::num(1), AT);
        let param = Bind::Named { name, kind, ty };
        let block = header.module_header(vec![param], AT).expect("a header");
        (name, block)
    }

    /// `keep : v₀ → … → vₙ → vₙ`, `keep = λ x₀ … xₙ. xₙ`, under these blocks: a signature that determines each of the variables `vars`, as an implicit one must be.
    fn keep_over(&mut self, under: &[&crate::build::Module<'static>], vars: &[Var<'static>]) {
        self.h.define_under(under, ("keep", false), |h, g| {
            let xs: Vec<_> = (0..vars.len())
                .map(|k| Var::given(&mut h.names, &nm(&format!("x{k}")), BY, AT).expect("a name"))
                .collect();
            let last = *vars.last().expect("one at least");
            let mut ty = g.local(last, AT);
            for v in vars.iter().rev() {
                let dom = g.local(*v, AT);
                ty = arrow(g, dom, ty);
            }
            let body = g.local(*xs.last().expect("one at least"), AT);
            let binders = xs.into_iter().map(LamBind::Name).collect();
            (ty, g.lam(binders, body, AT))
        });
    }
}

/// A `mod _` block is filled once. A host that enters a block again, after a group outside it or under other blocks than before, builds
/// what no text writes: a second header is another block. The session refuses each of them, as malformed, in words that
/// say what to do. A block inside the block may be left and the outer one gone on with; a `mutual` block of no member, which a text's fixity lines alone make, leaves no block; and a second block of
/// the same shape, with the first part's names applied to its variable, is a text's way to say it, and its print reads back.
#[test]
fn a_block_is_filled_once() {
    let mut c = Citing::of(&[("lib.Nat", NAT)]);
    let (nat, zero) = (c.item("lib.Nat", "ℕ"), c.item("lib.Nat", "zero"));
    let over = |c: &mut Citing, name: &str| {
        let mut header = c.h.b.module_group(&[]);
        let name = Var::given(&mut c.h.names, &nm(name), BY, AT).expect("a name");
        let (kind, ty) = (BinderKind::Explicit, header.global(nat, AT));
        let block = header.module_header(vec![Bind::Named { name, kind, ty }], AT);
        (name, block.expect("a header"))
    };
    let ((a, outer), (_, inner), (b, second)) =
        (over(&mut c, "a"), over(&mut c, "i"), over(&mut c, "b"));
    let ((_, third), (_, fourth)) = (over(&mut c, "d"), over(&mut c, "e"));
    let first = (c.h).define_under(&[&outer], ("first", false), |_, g| {
        (g.global(nat, AT), g.local(a, AT))
    });
    // (a block inside it is entered and left: the outer one still stands open)
    (c.h).define_under(&[&outer, &inner], ("within", false), |_, g| {
        (g.global(nat, AT), g.global(first, AT))
    });
    (c.h).define_under(&[&outer], ("on", false), |_, g| {
        (g.global(nat, AT), g.global(first, AT))
    });
    // (a `mutual` block of no member says nowhere which blocks it stands in)
    let empty = crate::build::mutual(&[], Vec::new(), false).expect("closes");
    assert!(c.h.entry.submit(&c.h.names, &empty).refused.is_none());
    (c.h).define_under(&[&outer], ("further", false), |_, g| {
        (g.global(nat, AT), g.global(first, AT))
    });
    c.h.define(("mid", false), |_, g| {
        (g.global(nat, AT), g.constructor_ref(vec![zero], AT))
    });
    let refused = |c: &mut Citing, name: &str, under: &[&crate::build::Module<'static>]| {
        let mut g = c.h.b.group(&[], under);
        let (ty, body) = (g.global(nat, AT), g.constructor_ref(vec![zero], AT));
        g.clause(Lhs::Alias, body, Vec::new(), AT);
        let declared = c.h.names.given(&nm(name), BY, AT).expect("a name");
        let out = (c.h.entry).submit(&c.h.names, &g.function(declared, ty).expect("closes"));
        let refusal = out.refused.expect("refused").message.to_string();
        let words = format!(
            "`{name}` enters a `mod _` block again, after a group outside that block or under other blocks than before; in a text the groups of a block stand together under its header: submit the groups of one block one after another, or make a second block with `module_group` and `module_header` and apply the first part's names to the second block's variables"
        );
        assert!(refusal.contains(&words), "{refusal}");
        assert_eq!(out.reports[0].status, Status::Rejected);
    };
    refused(&mut c, "again", &[&outer]);
    refused(&mut c, "inside-again", &[&outer, &inner]);
    // (The text's way. Its header was made before any group was submitted: a block counts as entered from the first group that is given it, not from `module_header`.)
    (c.h).define_under(&[&second], ("anew", false), |_, g| {
        let (head, at) = (g.global(first, AT), g.local(b, AT));
        (g.global(nat, AT), g.app(head, Argument::Explicit(at), AT))
    });
    // (left and entered in one step: under another block than before, and without the block that it stood in)
    refused(&mut c, "under-another", &[&third, &second]);
    (c.h).define_under(&[&third, &fourth], ("deep", false), |_, g| {
        (g.global(nat, AT), g.constructor_ref(vec![zero], AT))
    });
    refused(&mut c, "without-its-outer", &[&fourth]);
    let print = c.h.entry.printed();
    for line in [
        "-- `again` is left out of this print (no verdict changes): it enters a `mod _` block again\n",
        "-- `inside-again` is left out of this print (no verdict changes): it enters a `mod _` block again\n",
        "-- `under-another` is left out of this print (no verdict changes): it enters a `mod _` block again\n",
        "-- `without-its-outer` is left out of this print (no verdict changes): it enters a `mod _` block again\n",
        "mod _ (b : Nat.ℕ) where\n  abbrev pub anew : Nat.ℕ\n  anew = first b\n",
    ] {
        assert!(print.text.contains(line), "no {line:?} in\n{}", print.text);
    }
    assert_eq!(print.read_otherwise, Vec::new(), "{}", print.text);
}

/// Two arms of the rule that a `mod _` block is filled once. Each module of an entry has a text of its own, so after `Entry::next_module` a block
/// that the module before has left may be listed again. And `RecordingSession`, which elaborates nothing and which a front end's own tests run against, refuses what the real session refuses.
#[test]
fn the_next_module_begins_anew_and_the_recording_session_fills_a_block_once_too() {
    use crate::session::entry::{Session, testing::RecordingSession};
    type Block = crate::build::Module<'static>;
    fn built(
        b: &mut Builder<'static>,
        names: &mut NameTable<'static, 'static>,
        name: &str,
        under: &[&Block],
    ) -> Built<'static> {
        let mut g = b.group(&[], under);
        let (ty, body) = (g.universe(Level::num(1), AT), g.universe(Level::num(0), AT));
        g.clause(Lhs::Alias, body, Vec::new(), AT);
        g.function(names.given(&nm(name), BY, AT).expect("a name"), ty)
            .expect("closes")
    }
    let again = "enters a `mod _` block again";
    // the real session
    let mut c = Citing::of(&[]);
    let block =
        c.h.b
            .module_group(&[])
            .module_header(Vec::new(), AT)
            .expect("a header");
    for (name, under, refused) in [
        ("f", vec![&block], false),
        ("o", vec![], false),
        ("g", vec![&block], true),
    ] {
        let group = built(&mut c.h.b, &mut c.h.names, name, &under);
        let out = c.h.entry.submit(&c.h.names, &group);
        assert_eq!(
            out.refused
                .is_some_and(|r| r.message.to_string().contains(again)),
            refused,
            "{name}"
        );
    }
    c.h.entry.next_module("Next").expect("it begins");
    let group = built(&mut c.h.b, &mut c.h.names, "h", &[&block]);
    let out = c.h.entry.submit(&c.h.names, &group);
    assert!(out.refused.is_none(), "{:?}", out.refused);
    assert_eq!(
        out.reports[0].status,
        Status::Admitted,
        "{:?}",
        out.reports[0].errors
    );
    // the recording one
    let mut fake = RecordingSession::on_stack(antt_terms::StackBudget::UNLIMITED);
    let (mut b, mut names) = (fake.builder(), NameTable::unbranded(""));
    let block = b
        .module_group(&[])
        .module_header(Vec::new(), AT)
        .expect("a header");
    for (name, under, refused) in [
        ("f", vec![&block], false),
        ("o", vec![], false),
        ("g", vec![&block], true),
    ] {
        let group = built(&mut b, &mut names, name, &under);
        let out = Session::submit(&mut fake, &names, &group);
        assert_eq!(
            out.refused
                .is_some_and(|r| r.message.to_string().contains(again)),
            refused,
            "{name}"
        );
    }
}

/// Two data types of one module share a constructor's name. One of the two that is cited alone is written behind its type: bare, a reader would find both. Above
/// the second type's declaration a reader finds the first one's alone, and the name stays bare.
#[test]
fn one_of_the_modules_own_constructors_that_share_a_name_is_written_behind_its_type() {
    let mut c = Citing::of(&[]);
    let (l, l_nil) = c.data_with_nil("L");
    c.h.define(("early", false), |_, g| {
        (g.global(l, AT), g.constructor_ref(vec![l_nil], AT))
    });
    let (f, nil) = c.data_with_nil("F");
    c.h.define(("late", false), |_, g| {
        (g.global(l, AT), g.constructor_ref(vec![l_nil], AT))
    });
    c.h.define(("one", false), |_, g| {
        (g.global(f, AT), g.constructor_ref(vec![nil], AT))
    });
    // in a case of an `elim`
    c.h.define(("case", false), |_, g| {
        let case = crate::build::Case {
            con: PatHead::Con(vec![nil]),
            at: AT,
            pats: Vec::new(),
            body: g.constructor_ref(vec![nil], AT),
        };
        let of = g.constructor_ref(vec![nil], AT);
        (
            g.global(f, AT),
            g.elim(Some(of), Vec::new(), vec![case], AT),
        )
    });
    // in a clause's pattern: `same : F → F`, `same F.nil = F.nil`
    let mut g = c.h.b.group(&[], &[]);
    let (dom, cod) = (g.global(f, AT), g.global(f, AT));
    let ty = arrow(&mut g, dom, cod);
    let at_nil = g.pat_con(PatHead::Con(vec![nil]), Vec::new(), AT);
    let lhs = Lhs::Patterns {
        pats: vec![ArgPat::explicit(at_nil)],
        head_parts: vec![AT],
    };
    let body = g.constructor_ref(vec![nil], AT);
    g.clause(lhs, body, Vec::new(), AT);
    let name = c.h.names.given(&nm("same"), BY, AT).expect("a name");
    let out = (c.h.entry).submit(&c.h.names, &g.function(name, ty).expect("closes"));
    assert!(out.refused.is_none(), "{:?}", out.refused);
    let print = c.printed();
    for line in [
        "early = nil\n",
        "late = L.nil\n",
        "one = F.nil\n",
        "case = elim F.nil [ F.nil ↦ F.nil ]\n",
        "same F.nil = F.nil\n",
    ] {
        assert!(print.contains(line), "no {line:?} in\n{print}");
    }
}

/// So is one that is spelled like a definition derived for its type, and that definition is written with its prime.
#[test]
fn a_derived_definition_that_gave_way_is_written_with_its_prime() {
    const TEXT: &str = "data L : Type 0 where\n  Below : L\n\ndata F : Type 0 where\n  Below : F\n\none : F\none = F.Below\n\n\
                        memo : F → Type 0\nmemo = F.Below' λ _. L\n";
    let (path, stack) = (
        std::path::Path::new("Main.antt"),
        antt_terms::StackBudget::UNLIMITED,
    );
    let first = super::entry::printed(path, TEXT, stack, None, false).expect("it is driven");
    assert_eq!(first.print.text, TEXT);
    assert_eq!(reads_back(path, &first, true, stack, None), Ok(()));
}

/// So is one whose name is hidden by a name that cannot be respelled: a constructor of the type that is being declared, or a block's implicit parameter.
#[test]
fn an_own_constructor_that_is_hidden_for_good_is_written_behind_its_type() {
    const TEXT: &str = "data A : Type 0 where\n  nil : A\n  one : A\n\ndata P : A → Type 0 where\n  p : (x : A) → P x\n\n\
                        data C : Type 0 where\n  nil : C\n  k : P A.nil → C\n\nmod _ {one : Type 0} where\n  y : one → A\n  y v = A.one\n";
    let (path, stack) = (
        std::path::Path::new("Main.antt"),
        antt_terms::StackBudget::UNLIMITED,
    );
    let first = super::entry::printed(path, TEXT, stack, None, false).expect("it is driven");
    assert_eq!(first.print.text, TEXT);
    assert_eq!(reads_back(path, &first, true, stack, None), Ok(()));
}

/// Only the module's own constructors are written behind their type. One of a module beneath, which a child passes on while it keeps the type to itself, is written by the
/// child's name, though the module has a constructor of that name too: no path leads to its type.
#[test]
fn a_constructor_of_a_module_beneath_is_not_written_behind_its_type() {
    const DEEP: &str = "pub data F : Type 0 where\n  nil : F\n";
    const SUB: &str = "mod Deep\nfrom Main.Sub.Deep use F\npub from Main.Sub.Deep use nil\n\npub data U : Type 0 where\n  u : U\n\npub k : F → U\nk x = u\n";
    let mut c = Citing::over("", &[("Main.Sub", SUB)], &[("Main.Sub.Deep", DEEP)]);
    c.headed(&["Sub"], &[]);
    let [u, k, nil] = ["U", "k", "nil"].map(|name| c.item("Main.Sub", name));
    c.data_with_nil("L");
    c.h.define(("one", false), |_, g| {
        let (head, arg) = (g.global(k, AT), g.constructor_ref(vec![nil], AT));
        (g.global(u, AT), g.app(head, Argument::Explicit(arg), AT))
    });
    let print = c.printed();
    assert!(print.contains("one = Sub'.k Sub'.nil\n"), "{print}");
}

impl Citing {
    /// `data ty : Type 0 where nil : ty`: the type, and the constructor.
    fn data_with_nil(&mut self, ty: &str) -> (GlobalId, GlobalId) {
        let mut g = self.h.b.group(&[], &[]);
        let [d, nil] = [ty, "nil"].map(|n| self.h.names.given(&nm(n), BY, AT).expect("a name"));
        let of = g.sibling(d, AT);
        g.constructor_decl(&[nil], of);
        let u = g.universe(Level::num(0), AT);
        let built = g.data(d, Vec::new(), u).expect("closes");
        let out = self.h.entry.submit(&self.h.names, &built);
        assert!(out.refused.is_none(), "{:?}", out.refused);
        (out.minted[0].1, out.minted[1].1)
    }
}

/// A rule set that a host builds shares its name with no other declaration of the module, in either order: the kernel, which sees to that for all else, holds no set.
#[test]
fn a_built_ruleset_has_a_name_of_its_own() {
    let mut h = Host::over("");
    let define = |h: &mut Host, name| {
        h.define((name, false), |_, g| {
            (g.universe(Level::num(1), AT), g.universe(Level::num(0), AT))
        })
    };
    let t = define(&mut h, "T");
    let set = |h: &mut Host, name: &str| {
        let mut g = h.b.group(&[], &[]);
        let list = g.global(t, AT);
        let name = h.names.given(&nm(name), BY, AT).expect("a name");
        let built = g.ruleset(name, list).expect("closes");
        h.entry.submit(&h.names, &built).reports[0].errors.len()
    };
    assert_eq!(
        ["a", "a", "T", "b"].map(|name| set(&mut h, name)),
        [0, 1, 1, 0]
    );
    let mut g = h.b.group(&[], &[]);
    let [of, is] = [1, 0].map(|l| g.universe(Level::num(l), AT));
    g.clause(Lhs::Alias, is, Vec::new(), AT);
    let name = h.names.given(&nm("b"), BY, AT).expect("a name");
    let out = (h.entry).submit(&h.names, &g.function(name, of).expect("closes"));
    assert!(
        out.reports[0].errors[0]
            .words()
            .contains("already declared")
    );
}

/// Two levels of one name, a second or misplaced fixity, a header's stray level and a private header are refused.
#[test]
fn levels_fixities_and_marks_that_no_text_can_have_are_refused() {
    let mut h = Host::over("");
    let given = |h: &mut Host, name| h.names.given(&nm(name), BY, AT).expect("a name");
    let fixity = crate::ast::Fixity {
        assoc: crate::cst::Assoc::Left,
        level: 6,
    };
    let mut header = h.b.module_group(&[]);
    let a = Var::given(&mut h.names, &nm("A"), BY, AT).expect("a name");
    let param = Bind::Named {
        name: a,
        kind: BinderKind::Explicit,
        ty: header.universe(Level::param(0), AT),
    };
    let block = header.module_header(vec![param], AT).expect("closes");
    for (wrong, said) in [
        ("nothing", None),
        ("levels", Some("two level parameters")),
        ("another name", Some("the fixity of")),
        ("twice", Some("the fixity of")),
        ("header", Some("the header of")),
    ] {
        let [l, m, f, other] = ["l", "m", "◌+◌", "◌+◌"].map(|name| given(&mut h, name));
        let again = given(&mut h, "l");
        let mut g = match wrong {
            "levels" => h.b.group(&[l, again], &[]),
            "header" => h.b.group(&[l], &[&block]),
            _ => h.b.group(&[l, m], &[]),
        };
        g.fixity(if wrong == "another name" { other } else { f }, fixity);
        if wrong == "twice" {
            g.fixity(f, fixity);
        }
        let [of, is] = [1, 0].map(|l| g.universe(Level::num(l), AT));
        g.clause(Lhs::Alias, is, Vec::new(), AT);
        let out = (h.entry).submit(&h.names, &g.function(f, of).expect("closes"));
        let refused = out.refused.map(|r| r.message.finding());
        assert_eq!(refused.is_some(), said.is_some(), "{wrong}");
        assert!(
            refused.zip(said).is_none_or(|(r, s)| r.contains(s)),
            "{wrong}"
        );
    }
    let mut header = h.b.module_group(&[]);
    header.set_private();
    assert!(header.module_header(Vec::new(), AT).is_err());
}

/// A host builds a bundle and unfolds by it. It may not put it into a term, nor leave it empty.
#[test]
fn a_built_bundle_is_printed_as_its_line() {
    let mut h = Host::over("");
    let t = h.define(("T", false), |_, g| {
        g.set_abstract();
        (g.universe(Level::num(1), AT), g.universe(Level::num(0), AT))
    });
    let bundle = |h: &mut Host, name: &str, listed: Option<GlobalId>| {
        let mut g = h.b.group(&[], &[]);
        listed.into_iter().for_each(|it| g.unfold(it, AT));
        let name = h.names.given(&nm(name), BY, AT).expect("a name");
        (h.entry).submit(&h.names, &g.bundle(name, AT).expect("closes"))
    };
    let k = bundle(&mut h, "K", Some(t)).minted[0].1;
    h.define(("x", false), |h, g| {
        let unit = g.global(h.entry.prelude().named("⊥")[0].global, AT);
        g.set_abstract();
        g.unfold(k, AT);
        (g.global(t, AT), unit)
    });
    let mut g = h.b.group(&[], &[]);
    let (ty, body) = (g.universe(Level::num(0), AT), g.global(k, AT));
    g.clause(Lhs::Alias, body, Vec::new(), AT);
    let name = h.names.given(&nm("y"), BY, AT).expect("a name");
    let in_a_term = (h.entry).submit(&h.names, &g.function(name, ty).expect("closes"));
    let said = in_a_term.refused.expect("refused").message.to_string();
    assert!(
        said.starts_with("`K` names definitions to unfold"),
        "{said}"
    );
    assert!(bundle(&mut h, "none", None).refused.is_some());
    let print = h.entry.printed().text;
    assert!(print.contains("\npub unfolding K = (T)\n"), "{print}");
}

/// A `ruleset`'s list is one item of the grammar, so a lone entry under the mark `←` stands in parentheses.
#[test]
fn a_rulesets_lone_entry_under_the_mark_stands_in_parentheses() {
    let mut h = Host::over("");
    let t = h.define(("T", false), |_, g| {
        (g.universe(Level::num(1), AT), g.universe(Level::num(0), AT))
    });
    let mut g = h.b.group(&[], &[]);
    let entry = g.global(t, AT);
    let list = g.back(entry, AT);
    let name = h.names.given(&nm("rules"), BY, AT).expect("a name");
    h.entry
        .submit(&h.names, &g.ruleset(name, list).expect("closes"));
    let print = h.entry.printed();
    assert!(
        print.text.contains("pub ruleset rules = (← T)\n"),
        "{}",
        print.text
    );
    let stack = antt_terms::StackBudget::UNLIMITED;
    assert!(
        crate::parse_file(&print.text, stack).is_ok(),
        "{}",
        print.text
    );
}

/// A `where`-function sees itself and the ones before it, so a variable of its patterns may be spelled like a later one, and keeps its name.
#[test]
fn a_pattern_may_bind_the_name_of_a_later_where_function() {
    const TEXT: &str = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nf : ℕ → ℕ\nf n = first n\n  where\n    \
                        first : ℕ → ℕ\n    first d = d\n\n    d : ℕ\n    d = zero\n";
    let (path, stack) = (
        std::path::Path::new("Main.antt"),
        antt_terms::StackBudget::UNLIMITED,
    );
    let first = super::entry::printed(path, TEXT, stack, None, false).expect("it is driven");
    assert_eq!(first.print.text, TEXT);
    assert_eq!(reads_back(path, &first, true, stack, None), Ok(()));
}

/// An axiom is printed as it is written, alone and in a block, and the print reads back; so too where the group was built again through the
/// builder, with generated binders.
#[test]
fn an_axiom_is_printed_as_it_is_written() {
    const TEXT: &str = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\naxiom pub a {ℓ} : (A : Type ℓ) → A → ℕ\n\naxiom b : ℕ\n\n\
                        mod _ (n : ℕ) where\n  axiom c : ℕ → ℕ\n\nuses : ℕ\nuses = a ℕ b\n";
    let (path, stack) = (
        std::path::Path::new("Main.antt"),
        antt_terms::StackBudget::UNLIMITED,
    );
    let first = super::entry::printed(path, TEXT, stack, None, false).expect("it is driven");
    assert_eq!(first.print.text, TEXT);
    assert_eq!(reads_back(path, &first, true, stack, None), Ok(()));
    let axioms = (first.statuses.iter()).filter(|(_, status)| *status == Status::Axiom);
    assert_eq!(axioms.count(), 3, "{:?}", first.statuses);
    let twin = super::entry::printed(path, TEXT, stack, None, true).expect("it is driven");
    assert_eq!(twin.statuses, first.statuses);
    assert_eq!(reads_back(path, &twin, false, stack, None), Ok(()));
}

// ------------------------------------------------------------------------------- the bytes of a print

/// What is declared under a generated name is in no module's table, and the print does not call it `pub`.
#[test]
fn a_generated_declaration_is_not_marked_pub() {
    let mut h = Host::over("");
    for generated in [false, true] {
        h.define(("h", generated), |_, g| {
            (g.universe(Level::num(1), AT), g.universe(Level::num(0), AT))
        });
    }
    assert_eq!(
        h.printed().text,
        "abbrev pub h : Type 1\nh = Type 0\n\nabbrev h' : Type 1\nh' = Type 0\n"
    );
}

/// `f = λ x. x (x (… x))`, so many calls deep, submitted to an entry on a thread with so much stack. It is made by a builder that no stack
/// bounds: the entry's own allows one level for each 4 KiB of its stack. Returns whether the session took the group, and the print.
fn a_nest(calls: usize, stack_bytes: usize) -> (bool, Printed) {
    let nest = move || {
        let stack = antt_terms::StackBudget::at_thread_entry(stack_bytes);
        let opts = CheckOptions::on(stack);
        let mut entry = Entry::open("Main", &[], &mut NoModules, opts).expect("opens");
        entry.prints();
        let mut names = NameTable::unbranded("");
        let unbounded = antt_terms::StackBudget::UNLIMITED;
        let mut b = Builder::nth(unbounded, 0, entry.identity().clone());
        let mut g = b.group(&[], &[]);
        // (a signature that is refused, so that nothing goes down the body but the session's check and the print)
        let (f, a) = (g.universe(Level::num(0), AT), g.universe(Level::num(0), AT));
        let ty = g.app(f, Argument::Explicit(a), AT);
        let x = Var::given(&mut names, &nm("x"), BY, AT).expect("a name");
        let mut body = g.local(x, AT);
        for _ in 0..calls {
            let f = g.local(x, AT);
            body = g.app(f, Argument::Explicit(body), AT);
        }
        let body = g.lam(vec![LamBind::Name(x)], body, AT);
        g.clause(Lhs::Alias, body, Vec::new(), AT);
        let name = names.given(&nm("f"), BY, AT).expect("a name");
        let out = entry.submit(&names, &g.function(name, ty).expect("closes"));
        (out.refused.is_none(), entry.printed())
    };
    let thread = std::thread::Builder::new().stack_size(stack_bytes);
    thread.spawn(nest).expect("spawns").join().expect("ends")
}

/// Whether a group nests too deeply to print hangs on the group and not on the stack: it is counted.
#[test]
fn how_deep_a_print_goes_hangs_on_the_group_alone() {
    const LEFT_OUT: &str =
        "-- `f` is left out of this print (no verdict changes): it nests too deeply to print\n";
    for (calls, whole) in [(99_000, true), (101_000, false)] {
        let (small, large) = (a_nest(calls, 256 << 20), a_nest(calls, 1 << 30));
        assert!(small == large, "{calls} calls deep");
        let (taken, print) = small;
        assert!(taken, "{calls} calls deep");
        assert_eq!(print.incomplete, !whole, "{calls} calls deep");
        assert_eq!(print.text == LEFT_OUT, !whole, "{calls} calls deep");
    }
}

/// Where the stack runs out before a bound of the print's own is met, the print says that, and not that the group is at fault: in the
/// walk, and in the session's check, which takes less of the stack a level. (No depth is pinned, since frames change with the toolchain:
/// nests are tried that are each half as deep again as the last.)
#[test]
fn a_print_that_the_stack_cuts_short_says_so() {
    const LEFT_OUT: &str = "-- `f` is left out of this print (no verdict changes): the stack ran out on this run, which is no \
                            fault of the group; a run with more stack may print it\n";
    let (mut calls, mut in_the_walk, mut in_the_check) = (1_000, false, false);
    while calls < 1_000_000 {
        let (taken, print) = a_nest(calls, 4 << 20);
        assert_eq!(
            print.incomplete,
            print.text == LEFT_OUT,
            "{calls} calls deep"
        );
        assert!(taken || print.incomplete, "{calls} calls deep");
        in_the_walk |= taken && print.incomplete;
        in_the_check |= !taken;
        calls += calls / 2;
    }
    assert!(in_the_walk && in_the_check, "{in_the_walk} {in_the_check}");
}

/// A group that a builder of another entry made leaves a line too.
#[test]
fn a_group_of_another_entry_leaves_a_line() {
    let (mut h, mut other) = (Host::over(""), Host::over(""));
    let mut g = other.b.group(&[], &[]);
    let (ty, body) = (g.universe(Level::num(1), AT), g.universe(Level::num(0), AT));
    g.clause(Lhs::Alias, body, Vec::new(), AT);
    let name = h.names.given(&nm("f"), BY, AT).expect("a name");
    let out = h
        .entry
        .submit(&h.names, &g.function(name, ty).expect("closes"));
    assert!(out.refused.is_some());
    let print = h.entry.printed();
    assert_eq!(
        print.text,
        "-- a group is left out of this print (no verdict changes): a builder of another entry made it\n"
    );
    assert!(print.incomplete);
}

/// The plug-in of the root `S`, for the tests of [`print_modules`]'s bytes. `S.Nat`, `S.La` and `S.Lb` are texts; the last two each have a
/// data type with the constructors `nil` and `◌∙◌`, and `S.Lb` a definition named `*`. `S.Built` is filled: it has two children,
/// `use` lines that bring an operator, both `nil`s under the name `empty`, both `◌∙◌` and the `*` (each of which a text writes in a list, as any item),
/// and below them an operator's application, a
/// record, and a declaration under a generated name that uses what is shared. `S.Second` is filled too, and cites `S.Built`.
#[derive(Clone, Copy, Default)]
struct Shelf {
    /// it gives every module's children in the other order
    turned: bool,
    /// it stops the fill of `S.Built` after the first group
    stops: bool,
}

const NAT: &str = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ninfixl 6 ◌+◌\nabbrev pub ◌+◌ : ℕ → ℕ → ℕ\nzero + n = n\nsuc m + n = suc (m + n)\n";
const LA: &str = "infixr 5 ◌∙◌\npub data A : Type 0 where\n  nil : A\n  ◌∙◌ : A → A → A\n";
const LB: &str =
    "infixr 5 ◌∙◌\npub data B : Type 0 where\n  nil : B\n  ◌∙◌ : B → B → B\n\npub * : B\n* = nil\n";

impl Plugin for Shelf {
    fn root(&self) -> &str {
        "S"
    }
    fn describe(&self) -> String {
        BY.into()
    }
    fn children(&self, name: &str) -> Option<Vec<Child>> {
        let child = |name: &str, public| Child {
            name: name.to_string(),
            public,
        };
        let mut children = match name {
            "S" => ["Nat", "La", "Lb", "Built", "Second"]
                .map(|c| child(c, true))
                .to_vec(),
            "S.Built" => vec![child("Alpha", false), child("Zed", true)],
            _ => Vec::new(),
        };
        if self.turned {
            children.reverse();
        }
        Some(children)
    }
    fn module(&self, name: &str) -> Result<PluginModule, String> {
        let line = |path: &str, rename: Option<&str>| UseLine {
            applied: Default::default(),
            path: path.to_string(),
            rename: rename.map(nm),
            public: false,
            unfoldable: false,
            at: AT,
            form: None,
        };
        let built = |imports: &[&str], uses: Vec<UseLine>| BuiltModule {
            stretches: Vec::new(),
            uses: uses.into_iter().map(super::stated_use).collect(),
            imports: (imports.iter())
                .map(|module| crate::plugin::BuiltImport {
                    module: module.to_string(),
                    at: crate::span::Handle(1).into(),
                })
                .collect(),
            ..BuiltModule::default()
        };
        Ok(PluginModule {
            built: match name {
                "S.Built" => Some(built(
                    &["S.Nat", "S.La", "S.Lb"],
                    vec![
                        line("S.Nat.ℕ", None),
                        line("S.Nat.zero", None),
                        line("S.Nat.suc", None),
                        line("S.Nat.◌+◌", None),
                        line("S.La.A", None),
                        line("S.La.nil", Some("empty")),
                        line("S.Lb.nil", Some("empty")),
                        line("S.La.◌∙◌", None),
                        line("S.Lb.◌∙◌", None),
                        line("S.Lb.*", None),
                    ],
                )),
                "S.Second" => Some(built(&["S.Built", "S.Nat"], Vec::new())),
                // (texts: [`Shelf::resolver`])
                "S.Nat" | "S.La" | "S.Lb" | "S.Built.Alpha" | "S.Built.Zed" => None,
                _ => return Err(format!("no module `{name}`")),
            },
            syntax: Vec::new(),
            identity: String::new(),
            keeps_its_imports: false,
        })
    }
    fn build(&self, at: &Bracket<'_>, cx: &mut Scope<'_, '_, '_>) -> Result<Node, Refusal> {
        cx.term(at.body)
    }
    fn format(&self, at: &Bracket<'_>, _: &mut FmtScope<'_>) -> Result<String, Refusal> {
        Ok(at.text().into())
    }
    fn fill<'t>(
        &self,
        name: &str,
        mut m: Filling<'_, 't>,
        mut names: NameTable<'_, 't>,
    ) -> Result<(), Refusal> {
        let mut b = m.builder();
        let one = |m: &mut Filling<'_, 't>, module: &str, name: &str| {
            m.named(module, &nm(name))[0].global
        };
        let nat = one(&mut m, "S.Nat", "ℕ");
        if name == "S.Second" {
            // again : ℕ, again = two
            let mut g = b.group(&[], &[]);
            let (ty, body) = (
                g.global(nat, AT),
                g.global(one(&mut m, "S.Built", "two"), AT),
            );
            g.clause(Lhs::Alias, body, Vec::new(), AT);
            let again = names.given(&nm("again"), BY, AT)?;
            m.submit(&names, &g.function(again, ty).expect("closes"));
            return Ok(());
        }
        // two : ℕ, two = suc zero + suc zero
        let [zero, suc, plus] = ["zero", "suc", "◌+◌"].map(|name| one(&mut m, "S.Nat", name));
        let mut g = b.group(&[], &[]);
        let [l, r] = [(); 2].map(|()| {
            let (f, a) = (
                g.constructor_ref(vec![suc], AT),
                g.constructor_ref(vec![zero], AT),
            );
            g.app(f, Argument::Explicit(a), AT)
        });
        let body = g.op_app(OpHead::Global(plus), vec![AT], vec![Some(l), Some(r)], AT);
        let ty = g.global(nat, AT);
        g.clause(Lhs::Alias, body, Vec::new(), AT);
        let two = names.given(&nm("two"), BY, AT)?;
        m.submit(&names, &g.function(two, ty).expect("closes"));
        if self.stops {
            return Err(Refusal::new(AT, "the host has had enough"));
        }
        // record Pair : Type 0 where fst : ℕ, snd : ℕ
        let mut g = b.group(&[], &[]);
        for field in ["fst", "snd"] {
            let (field, ty) = (names.given(&nm(field), BY, AT)?, g.global(nat, AT));
            g.field_decl(Var::of(&names, field), ty, None);
        }
        let (pair, ty) = (
            names.given(&nm("Pair"), BY, AT)?,
            g.universe(Level::num(0), AT),
        );
        m.submit(&names, &g.record(pair, Vec::new(), ty).expect("closes"));
        // aux : A, aux = (empty ∙ empty) ∙ empty, under a generated name: the candidates as the module's own table has them
        let own = m.exports();
        let [empty, dot] = ["empty", "◌∙◌"].map(|name| -> Vec<GlobalId> {
            let shared = own.names.iter().filter(|row| row.spelling == name);
            shared.map(|row| row.global).collect()
        });
        assert_eq!((empty.len(), dot.len()), (2, 2));
        let mut g = b.group(&[], &[]);
        let [x, y, z] = [(); 3].map(|()| Some(g.constructor_ref(empty.clone(), AT)));
        let left = g.op_app(OpHead::Con(dot.clone()), vec![AT], vec![x, y], AT);
        let body = g.op_app(OpHead::Con(dot), vec![AT], vec![Some(left), z], AT);
        let ty = g.global(one(&mut m, "S.La", "A"), AT);
        g.clause(Lhs::Alias, body, Vec::new(), AT);
        let aux = names.generated(&nm("aux"), BY, AT)?;
        let aux = m
            .submit(&names, &g.function(aux, ty).expect("closes"))
            .generated[0]
            .1;
        // e : A, e = aux
        let mut g = b.group(&[], &[]);
        let (ty, body) = (g.global(one(&mut m, "S.La", "A"), AT), g.global(aux, AT));
        g.clause(Lhs::Alias, body, Vec::new(), AT);
        let e = names.given(&nm("e"), BY, AT)?;
        m.submit(&names, &g.function(e, ty).expect("closes"));
        Ok(())
    }
}

impl Shelf {
    fn resolver(self) -> WithPlugins<'static> {
        let texts = [
            ("S.Nat", NAT),
            ("S.La", LA),
            ("S.Lb", LB),
            ("S.Built.Alpha", ""),
            ("S.Built.Zed", ""),
        ];
        let texts = texts.map(|(name, text)| (name.to_string(), text.to_string()));
        let plugins = Plugins::new(vec![Arc::new(self)]).expect("one");
        let inner = Box::new(MemoryModules(Map::from_iter(texts)));
        WithPlugins::new(inner, plugins).expect("each root is a library")
    }

    /// The prints of `names`, all of whose declarations are admitted, and none of which stopped unless the plug-in stops.
    fn prints(self, names: &[&str], opts: CheckOptions) -> Vec<(String, Printed)> {
        let names: Vec<String> = names.iter().map(|name| name.to_string()).collect();
        let printed = print_modules(&names, &mut self.resolver(), opts).expect("it opens");
        for name in &names {
            let m = printed.checked.module(name).expect("reported");
            let wrong = (m.decls.iter()).find(|d| d.status != Status::Admitted);
            assert!(wrong.is_none(), "{name}: {:?}", wrong.map(|d| &d.errors));
            let stopped = m.stopped.as_ref().map(|e| e.message.finding());
            let stops = self.stops && name == "S.Built";
            assert_eq!(stopped.is_some(), stops, "{name}: {stopped:?}");
        }
        // (by the road that a host takes, the net has nothing to say of these either)
        for (name, print) in printed.prints.iter().filter(|_| !self.stops) {
            assert_eq!(print.read_otherwise, Vec::new(), "{name}:\n{}", print.text);
        }
        printed.prints
    }
}

const BUILT: &str = "mod Alpha\npub mod Zed\nfrom S.Nat use ℕ, zero, suc, ◌+◌\nfrom S.La use A\nfrom S.La use nil as empty\nfrom S.Lb use nil as empty\nfrom S.La use ◌∙◌\nfrom S.Lb use ◌∙◌, «*»\n\n\
                     abbrev pub two : ℕ\ntwo = suc zero + suc zero\n";

/// One built module has one print, to the byte and to the place: with no cache, over an empty one, over a full one, after a check;
/// in whatever order the modules are named, and so loaded; in whatever order the host gives a module's children; and however many
/// threads read the cache.
#[test]
fn one_built_module_has_one_print() {
    antt_terms::with_large_stack(|stack| {
        let dir = std::env::temp_dir().join(format!("antt-one-print-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let cached = |threads| CheckOptions {
            cache: Some(Cache {
                dir: dir.clone(),
                threads,
            }),
            ..CheckOptions::on(stack)
        };
        let (shelf, forth) = (Shelf::default(), ["S.Built", "S.Second"]);
        let first = shelf.prints(&forth, CheckOptions::on(stack));
        let [(built, print), (second, _)] = &first[..] else {
            panic!("two are filled: {first:?}");
        };
        assert_eq!((built.as_str(), second.as_str()), ("S.Built", "S.Second"));
        assert!(!print.incomplete);
        assert_eq!(
            print.text,
            format!(
                "{BUILT}\npub record Pair : Type 0 where\n  pub fst : ℕ\n  pub snd : ℕ\n\n\
                 abbrev aux : A\naux = (empty ∙ empty) ∙ empty\n\nabbrev pub e : A\ne = aux\n"
            )
        );
        let both: Box<[std::sync::Arc<str>]> = ["S.La.A.nil".into(), "S.Lb.B.nil".into()].into();
        let shared = (print.places.iter()).filter(|p| p.stands == Stands::OneOf(both.clone()));
        // (on the two lines that bring them, at the path and at the name, and at the three uses)
        assert_eq!(shared.count(), 7, "{:?}", print.places);
        // the texts alone
        let (names, opts) = (forth.map(str::to_string), CheckOptions::on(stack));
        let alone = crate::session::print_texts(&names, &mut shelf.resolver(), opts);
        let whole = first.iter().map(|(name, it)| {
            let text = it.text.clone();
            let print = crate::print::Printed {
                text,
                ..Default::default()
            };
            (name.clone(), print)
        });
        assert!(alone.expect("it opens").prints == whole.collect::<Vec<_>>());
        // over an empty cache; over what that left, the imports' files; and after a check, which leaves the two modules' own
        assert!(shelf.prints(&forth, cached(0)) == first);
        assert!(shelf.prints(&forth, cached(0)) == first);
        let roots = forth.map(str::to_string);
        let checked = check_modules(&roots, &mut shelf.resolver(), cached(0)).expect("it opens");
        assert!(
            checked
                .module("S.Built")
                .is_some_and(|m| m.stopped.is_none())
        );
        let file = cached(0).cache.map(|cache| cache.path_of("S.Built"));
        assert!(file.is_some_and(|file| file.exists()));
        assert!(shelf.prints(&forth, cached(0)) == first);
        // with `S.Lb` loaded before `S.La`, the modules named the other way round, and the children given so
        let turned = Shelf {
            turned: true,
            ..shelf
        };
        let back = ["S.Lb", "S.Second", "S.Built"];
        assert!(turned.prints(&back, CheckOptions::on(stack)) == first);
        assert!(turned.prints(&back, cached(4)) == first);
        let _ = std::fs::remove_dir_all(&dir);
        assert!(turned.prints(&back, cached(4)) == first);
        let _ = std::fs::remove_dir_all(&dir);
    });
}

/// The print of a module whose plug-in stopped has what was submitted until then, and says that it is not the whole.
#[test]
fn a_print_that_ends_early_says_so() {
    antt_terms::with_large_stack(|stack| {
        let stops = Shelf {
            stops: true,
            ..Shelf::default()
        };
        let prints = stops.prints(&["S.Built"], CheckOptions::on(stack));
        let [(_, print)] = &prints[..] else {
            panic!("one is filled: {prints:?}");
        };
        assert_eq!(
            print.text,
            format!(
                "{BUILT}\n-- the module stopped here, and this print with it: the module's report says why\n"
            )
        );
        assert!(print.incomplete);
    });
}

// ------------------------------------------------------------------------------- the print's own lines

/// A host whose module `Main` states each of `files` as an import. With it: the files, for the reading back.
struct Citing {
    h: Host,
    files: Vec<(String, String)>,
}

const OWN: &str = "-- the `use` lines below are this print's own: the module states none of them\n";

impl Citing {
    fn of(files: &[(&str, &str)]) -> Citing {
        Citing::over("", files, &[])
    }

    /// The same over `text`, stretches of which the host has antt read. `others`: files that are there, and that the module does not state.
    fn over(text: &'static str, files: &[(&str, &str)], others: &[(&str, &str)]) -> Citing {
        let lines: Vec<_> = (files.iter())
            .map(|(module, _)| ImportLine {
                module: module.to_string(),
                at: AT,
            })
            .collect();
        let files: Vec<_> = (files.iter().chain(others))
            .map(|(name, text)| (name.to_string(), text.to_string()))
            .collect();
        let mut resolve = MemoryModules(files.iter().cloned().collect());
        let opts = CheckOptions::on(antt_terms::StackBudget::UNLIMITED);
        let mut entry = Entry::open("Main", &lines, &mut resolve, opts).expect("opens");
        entry.prints();
        let h = Host {
            b: entry.builder(),
            names: NameTable::unbranded(text),
            entry,
        };
        Citing { h, files }
    }

    /// The module has these children, each `pub`, and states these `use` lines.
    fn headed(&mut self, children: &[&str], uses: &[UseLine]) {
        let available: crate::scope::Available = (self.h.entry.imports().iter())
            .map(|(line, found)| (line.module.clone(), found.clone()))
            .collect();
        let children = children.iter().map(|name| Child {
            name: name.to_string(),
            public: true,
        });
        let loaded = std::sync::Arc::new(crate::scope::with_reasons_in_words(&available));
        let read = (self.h.entry).headed(children.collect(), uses, &loaded);
        read.unwrap_or_else(|refused| panic!("{}", refused.message));
    }

    /// The item that the row `name` of the stated import `module` denotes.
    fn item(&self, module: &str, name: &str) -> GlobalId {
        let rows = self.h.entry.named(module, &nm(name));
        rows.first()
            .unwrap_or_else(|| panic!("{module} has {name}"))
            .global
    }

    /// `name : Type 1`, `name = item`.
    fn cites(&mut self, name: &str, item: GlobalId) {
        self.h.define((name, false), |_, g| {
            (g.universe(Level::num(1), AT), g.global(item, AT))
        });
    }

    /// The print's text, which has been checked as the module `Main` over the same files, and found to have as many declarations, all admitted,
    /// for each of which the kernel holds what it holds for the built one.
    fn printed(mut self) -> String {
        let print = self.h.entry.printed();
        let built = self.h.entry.held_so_far();
        let fin = self.h.entry.finish(&self.h.names);
        let main = ("Main".to_string(), print.text.clone());
        let mut resolve = MemoryModules(self.files.into_iter().chain([main]).collect());
        let opts = CheckOptions::on(antt_terms::StackBudget::UNLIMITED);
        let checked = check_modules(&["Main".to_string()], &mut resolve, opts).expect("it opens");
        let views = crate::report::library_kernel_views(&checked);
        let read = checked.module("Main").expect("reported");
        let views = (checked.modules.iter().zip(views)).find(|(m, _)| m.name == "Main");
        let names = read.decls.iter().map(|d| d.name.clone());
        let held: Vec<_> = names.zip(views.expect("reported").1).collect();
        let wrong: Vec<_> = (read.stopped.iter())
            .chain(read.decls.iter().flat_map(|d| &d.errors))
            .map(|e| e.message.finding())
            .collect();
        assert_eq!(wrong, Vec::<String>::new(), "{}", print.text);
        assert_eq!(read.decls.len(), fin.report.decls.len(), "{}", print.text);
        assert!(!print.incomplete, "{}", print.text);
        let other = built.iter().zip(&held).find(|(built, read)| built != read);
        assert_eq!(
            other, None,
            "it reads back to something else:\n{}",
            print.text
        );
        // (so the net has nothing to say of it)
        assert_eq!(print.read_otherwise, Vec::new(), "{}", print.text);
        print.text
    }
}

const LOW: &str = "abbrev pub two : Type 1\ntwo = Type 0\n";

/// An item of another module that no line of the header brings is written behind its module's name, which a line of the print's own brings.
/// The line stands under the stated ones, and a comment tells the two apart.
#[test]
fn what_no_line_brings_gets_a_line_of_the_prints_own() {
    let mut c = Citing::of(&[("lib.Low", LOW)]);
    let two = c.item("lib.Low", "two");
    c.cites("c", two);
    c.cites("d", two);
    assert_eq!(
        c.printed(),
        format!(
            "{OWN}use lib.Low\n\nabbrev pub c : Type 1\nc = Low.two\n\nabbrev pub d : Type 1\nd = Low.two\n"
        )
    );
}

/// The name that a line of the print's own gives a module is one that nothing of the module's own is spelled like, wherever in the module
/// that stands: a declaration after the first citation, a binder, a part of a binder's name that is shaped like an operator's. And two
/// modules whose paths end alike get two names.
#[test]
fn a_modules_name_in_the_print_gives_way_to_the_modules_own_names() {
    // a declaration, below the citation
    let mut c = Citing::of(&[("lib.Low", LOW)]);
    let two = c.item("lib.Low", "two");
    c.cites("c", two);
    c.cites("Low", two);
    let text = c.printed();
    assert!(
        text.starts_with(&format!("{OWN}use lib.Low as Low'\n")),
        "{text}"
    );
    assert!(
        text.contains("c = Low'.two") && text.contains("Low = Low'.two"),
        "{text}"
    );
    // a binder, in another group than the citation; and one of whose name it would be a part
    for binder in ["Low", "Low◌z"] {
        let mut c = Citing::of(&[("lib.Low", LOW)]);
        let two = c.item("lib.Low", "two");
        c.cites("c", two);
        c.h.define(("id", false), |h, g| {
            let x = Var::given(&mut h.names, &nm(binder), BY, AT).expect("a name");
            let (a, b) = (g.universe(Level::num(0), AT), g.universe(Level::num(0), AT));
            let body = g.local(x, AT);
            (arrow(g, a, b), g.lam(vec![LamBind::Name(x)], body, AT))
        });
        let text = c.printed();
        assert!(text.contains("use lib.Low as Low'\n"), "{binder}: {text}");
    }
    // a child of the module
    let mut c = Citing::over("", &[("lib.Low", LOW)], &[("Main.Low", "")]);
    c.headed(&["Low"], &[]);
    let two = c.item("lib.Low", "two");
    c.cites("c", two);
    let text = c.printed();
    assert!(
        text.starts_with(&format!("pub mod Low\n{OWN}use lib.Low as Low'\n")),
        "{text}"
    );
    // a module that a stated line brings
    let mut c = Citing::of(&[("a.Low", LOW), ("b.Low", LOW)]);
    let stated = UseLine {
        applied: Default::default(),
        path: "b.Low".to_string(),
        rename: None,
        public: false,
        unfoldable: false,
        at: AT,
        form: None,
    };
    c.headed(&[], &[stated]);
    let (one, other) = (c.item("a.Low", "two"), c.item("b.Low", "two"));
    c.cites("c", other);
    c.cites("d", one);
    let text = c.printed();
    assert!(
        text.starts_with(&format!("use b.Low\n{OWN}use a.Low as Low'\n")),
        "{text}"
    );
    assert!(
        text.contains("c = Low.two") && text.contains("d = Low'.two"),
        "{text}"
    );
    // a spelling that differs in its case is another
    let mut c = Citing::of(&[("lib.Low", LOW)]);
    let two = c.item("lib.Low", "two");
    c.cites("low", two);
    assert!(c.printed().contains("use lib.Low\n"));
    // two modules
    let mut c = Citing::of(&[("a.Low", LOW), ("b.Low", LOW)]);
    let (one, other) = (c.item("a.Low", "two"), c.item("b.Low", "two"));
    c.cites("c", other);
    c.cites("d", one);
    let text = c.printed();
    assert!(
        text.starts_with(&format!("{OWN}use a.Low\nuse b.Low as Low'\n")),
        "{text}"
    );
    assert!(
        text.contains("c = Low'.two") && text.contains("d = Low.two"),
        "{text}"
    );
}

/// An operator of another module that the tree applies is brought bare, with its fixity, and stands in operator form. Not where a part of its
/// name is a name of the module's own: there it is written prefix, behind its module's name.
#[test]
fn an_operator_that_is_applied_is_brought_bare() {
    let sum = |c: &mut Citing, name: &str| {
        let item = |c: &Citing, name: &str| c.item("lib.Nat", name);
        let (nat, zero, plus) = (item(c, "ℕ"), item(c, "zero"), item(c, "◌+◌"));
        c.h.define((name, false), |_, g| {
            let mut z = || Some(g.constructor_ref(vec![zero], AT));
            let (l, m, r) = (z(), z(), z());
            let left = g.op_app(OpHead::Global(plus), vec![AT], vec![l, m], AT);
            let body = g.op_app(OpHead::Global(plus), vec![AT], vec![Some(left), r], AT);
            (g.global(nat, AT), body)
        });
    };
    let mut c = Citing::of(&[("lib.Nat", NAT)]);
    sum(&mut c, "three");
    assert_eq!(
        c.printed(),
        format!(
            "{OWN}use lib.Nat\nfrom lib.Nat use ◌+◌\n\nabbrev pub three : Nat.ℕ\nthree = Nat.zero + Nat.zero + Nat.zero\n"
        )
    );
    let mut c = Citing::of(&[("lib.Nat", NAT)]);
    sum(&mut c, "+");
    let text = c.printed();
    assert!(!text.contains("from lib.Nat use ◌+◌"), "{text}");
    assert!(
        text.contains("Nat.◌+◌ (Nat.◌+◌ Nat.zero Nat.zero) Nat.zero"),
        "{text}"
    );
}

/// An item that reaches the module through a stated import which passes it on is written through that import, and not by the module that
/// declares it, which the module does not state. A constructor whose type alone is passed on stands behind the type.
#[test]
fn what_a_stated_import_passes_on_is_written_through_it() {
    let front = "pub from lib.Nat use ℕ, ◌+◌\n";
    let mut c = Citing::over("", &[("lib.Front", front)], &[("lib.Nat", NAT)]);
    let nat = c.item("lib.Front", "ℕ");
    // (no row of the stated import denotes the constructor)
    let rows = Vec::from_iter(
        c.h.entry
            .scope_table()
            .all()
            .map(|(g, row)| (row.clone(), g.0)),
    )
    .into_iter();
    let zero = rows
        .filter(|(row, _)| row.name == "zero")
        .map(|(_, k)| GlobalId(k));
    let zero = Vec::from_iter(zero).pop().expect("a constructor");
    c.h.define(("z", false), |_, g| {
        (g.global(nat, AT), g.constructor_ref(vec![zero], AT))
    });
    assert_eq!(
        c.printed(),
        format!("{OWN}use lib.Front\n\nabbrev pub z : Front.ℕ\nz = Front.ℕ.zero\n")
    );
}

/// Stated lines may bring an item and a module under one name. Behind it the item's members are read first. So what a member covers stands by its
/// whole path, and the rest of the module behind the name.
#[test]
fn what_a_member_covers_is_not_written_behind_a_name_that_stated_lines_share() {
    let r = "pub data U : Type 0 where\n  u : U\n\npub record R : Type 0 where\n  pub f : U\n\n\
             abbrev pub f : Type 1\nf = Type 0\n\nabbrev pub g : Type 1\ng = Type 0\n";
    let mut c = Citing::of(&[("c.R", r)]);
    let stated = |path: &str| UseLine {
        applied: Default::default(),
        path: path.to_string(),
        rename: None,
        public: false,
        unfoldable: false,
        at: AT,
        form: None,
    };
    c.headed(&[], &[stated("c.R"), stated("c.R.R")]);
    let (f, g) = (c.item("c.R", "f"), c.item("c.R", "g"));
    c.cites("covered", f);
    c.cites("free", g);
    // (that it reads back to what was built is asked by `printed`)
    let text = c.printed();
    assert!(
        text.contains("covered = c.R.f") && text.contains("free = R.g"),
        "{text}"
    );
}

/// A whole path reads back where nobody has read the `mod` lines of the modules that it passes, as of an import that is stated by its whole name.
#[test]
fn a_whole_path_reads_back_where_no_line_above_its_module_was_read() {
    let r = "pub record R : Type 1 where\n  pub f : Type 0\n\nabbrev pub f : Type 1\nf = Type 0\n";
    let mut c = Citing::of(&[("a.b.R", r)]);
    let line = |path: &str| UseLine::new(path, None, false, false, AT);
    c.headed(&[], &[line("a.b.R"), line("a.b.R.R")]);
    let f = c.item("a.b.R", "f");
    c.cites("covered", f);
    let text = c.printed();
    assert!(text.ends_with("covered = a.b.R.f\n"), "{text}");
}

/// The member itself is written `Q.nil`, though the module has another type's constructor under that name.
#[test]
fn a_member_that_covers_a_name_is_written_behind_the_shared_name() {
    let m = "pub data A : Type 0 where\n  nil : A\n\npub data B : Type 0 where\n  nil : B\n";
    let mut c = Citing::of(&[("c.M", m)]);
    let as_q = |path: &str| UseLine::new(path, Some(nm("Q")), false, false, AT);
    c.headed(&[], &[as_q("c.M"), as_q("c.M.A")]);
    let (a, nil) = (c.item("c.M", "A"), c.item("c.M", "nil"));
    c.h.define(("t", false), |_, g| {
        (g.global(a, AT), g.constructor_ref(vec![nil], AT))
    });
    let text = c.printed();
    assert!(text.contains("t = Q.nil"), "{text}");
}

/// The pair may come through a module that passes both on from a private child. No whole path leads to the module's items then, and the shared name does.
#[test]
fn a_module_that_is_passed_on_beside_an_item_of_its_name_is_written_behind_that_name() {
    let face = "mod Defs\npub use lib.F.Defs.E\npub from lib.F.Defs use E\n";
    let defs = "pub mod E\n\nabbrev pub E : Type 1\nE = Type 0\n";
    let e = "abbrev pub x : Type 1\nx = Type 0\n";
    let below = [("lib.F.Defs", defs), ("lib.F.Defs.E", e)];
    let mut c = Citing::over("", &[("lib.F", face)], &below);
    c.headed(&[], &[UseLine::new("lib.F.E", None, false, false, AT)]);
    let mut rows = Vec::from_iter(
        c.h.entry
            .scope_table()
            .all()
            .map(|(g, row)| (row.clone(), g.0)),
    )
    .into_iter();
    let x = rows.find(|(row, _)| row.name == "x").expect("a row").1;
    c.cites("y", GlobalId(x));
    assert_eq!(
        c.printed(),
        "use lib.F.E\nfrom lib.F use E\n\nabbrev pub y : Type 1\ny = E.x\n"
    );
}

/// No path goes down from a stated module through a private `mod` line. What is declared there is written by a row that passes it on: of the stated module, or where a member
/// covers that text, by the module's whole path.
#[test]
fn what_a_private_child_declares_is_written_by_a_row_that_passes_it_on() {
    let face = "mod Defs\npub from lib.F.Defs use x\n";
    let defs = "abbrev pub x : Type 1\nx = Type 0\n";
    let t = "pub data F : Type 0 where\n  x : F\n";
    for (lines, written) in [(&["lib.F"][..], "F.x"), (&["lib.F", "lib.T.F"], "lib.F.x")] {
        let stated = [("lib.F", face), ("lib.T", t)];
        let mut c = Citing::over("", &stated, &[("lib.F.Defs", defs)]);
        let line = |path: &&str| UseLine::new(*path, None, false, false, AT);
        c.headed(&[], &lines.iter().map(line).collect::<Vec<_>>());
        let x = c.item("lib.F", "x");
        c.cites("y", x);
        let text = c.printed();
        assert!(text.ends_with(&format!("y = {written}\n")), "{text}");
    }
}

/// A stated line may bring a module through a row that a type shares. What that module passes on is written behind its name, an operator is brought through it, and no path goes down
/// into the module that declares them, which no line has loaded.
#[test]
fn what_a_module_behind_a_shared_row_passes_on_is_written_through_it() {
    let face = "pub mod Core\npub mod Q0\npub use lib.F.Q0 as Q\npub from lib.F.Core use Q\n";
    let q = "pub from lib.F.Core use x, ◌∙◌\n";
    let core = "pub data Q : Type 0 where\n  q : Q\n\npub x : Q\nx = q\n\ninfixl 6 ◌∙◌\npub ◌∙◌ : Q → Q → Q\na ∙ b = a\n";
    let below = [("lib.F.Q0", q), ("lib.F.Core", core)];
    let mut c = Citing::over("", &[("lib.F", face)], &below);
    let line = |path: &str| UseLine::new(path, None, false, false, AT);
    c.headed(&[], &[line("lib.F"), line("lib.F.Q")]);
    let item = |name: &str| {
        let mut rows = Vec::from_iter(
            c.h.entry
                .scope_table()
                .all()
                .map(|(g, row)| (row.clone(), g.0)),
        )
        .into_iter();
        GlobalId(rows.find(|(row, _)| row.name == name).expect("a row").1)
    };
    let (ty, x, op) = (item("Q"), item("x"), item("◌∙◌"));
    c.h.define(("y", false), |_, g| {
        let both = vec![Some(g.global(x, AT)), Some(g.global(x, AT))];
        (
            g.global(ty, AT),
            g.op_app(OpHead::Global(op), vec![AT], both, AT),
        )
    });
    let text = c.printed();
    let (brought, used) = ("from lib.F.Q use ◌∙◌\n", "y = Q.x ∙ Q.x\n");
    assert!(text.contains(brought) && text.ends_with(used), "{text}");
}

/// Constructors that share a name in a private module are written by the row of the module that passes them on.
#[test]
fn constructors_that_a_private_module_shares_are_written_by_the_row_that_passes_them_on() {
    let core = "pub data A : Type 0 where\n  nil : A\n\npub data C : Type 0 where\n  nil : C\n";
    let face = "mod Core\npub from lib.F.Core use A, nil as empty\n";
    let mut c = Citing::over("", &[("lib.F", face)], &[("lib.F.Core", core)]);
    let both = c.h.entry.named("lib.F", &nm("empty"));
    let both: Vec<_> = both.iter().map(|row| row.global).collect();
    let a = c.item("lib.F", "A");
    c.h.define(("y", false), |_, g| {
        (g.global(a, AT), g.constructor_ref(both, AT))
    });
    let text = c.printed();
    assert!(
        text.contains("use lib.F\n") && text.ends_with("y = F.empty\n"),
        "{text}"
    );
}

/// A name that constructors share goes by the rule for every name: where a member covers the best text for them, or a name hides it that cannot give way, the next is written,
/// and last a whole path, behind `package.` where its first name is hidden too.
#[test]
fn a_shared_name_that_is_covered_or_hidden_is_written_another_way() {
    let core = "pub data A : Type 0 where\n  nil : A\n\npub data C : Type 0 where\n  nil : C\n";
    let face = "mod Core\npub from lib.F.Core use A, C, nil\n";
    let covers = "pub data F : Type 0 where\n  nil : F\n";
    let as_o = UseLine::new("lib.T.F", Some(nm("O")), false, false, AT);
    let as_lib = UseLine::new("lib.T.F", Some(nm("lib")), false, false, AT);
    // the module that has the name; the stated lines; an implicit parameter of a block around the use; what is written
    for (module, lines, hider, written) in [
        (
            "lib.F",
            vec![stated("lib.T.F"), stated("lib.F")],
            "x",
            "lib.F.nil",
        ),
        (
            "lib.F",
            vec![stated("lib.T.F"), stated("lib.F")],
            "lib",
            "package.lib.F.nil",
        ),
        ("lib.F", vec![stated("lib.F")], "F", "lib.F.nil"),
        ("lib.F", vec![stated("lib.F.nil")], "nil", "F.nil"),
        ("lib.O", vec![as_o, stated("lib.O")], "x", "lib.O.nil"),
        ("lib.O", vec![as_lib], "x", "package.lib.O.nil"),
        ("lib.O", vec![stated("lib.O")], "O", "lib.O.nil"),
        ("lib.O", vec![stated("lib.O.nil")], "nil", "lib.O.nil"),
        ("lib.O", vec![stated("lib.O.A.nil")], "x", "lib.O.nil"),
        ("lib.O", vec![], "lib", "package.lib.O.nil"),
    ] {
        let files = [("lib.F", face), ("lib.O", core), ("lib.T", covers)];
        let mut c = Citing::over("", &files, &[("lib.F.Core", core)]);
        c.headed(&[], &lines);
        let both = c.h.entry.named(module, &nm("nil"));
        let both: Vec<_> = both.iter().map(|row| row.global).collect();
        let a = c.item(module, "A");
        let (x, block) = c.block_over(hider, BinderKind::Implicit);
        c.h.define_under(&[&block], ("y", false), |h, g| {
            let v = Var::given(&mut h.names, &nm("v"), BY, AT).expect("a name");
            let (dom, cod) = (g.local(x, AT), g.global(a, AT));
            let body = g.constructor_ref(both, AT);
            (arrow(g, dom, cod), g.lam(vec![LamBind::Name(v)], body, AT))
        });
        let text = c.printed();
        assert!(text.ends_with(&format!("y = λ v. {written}\n")), "{text}");
    }
    // the module's own
    const OWN_TWO: &str = "data A : Type 0 where\n  nil : A\n\ndata C : Type 0 where\n  nil : C\n\nmod _ {nil : Type 0} where\n  y : nil → A\n  y v = Main.nil\n";
    let (path, stack) = (
        std::path::Path::new("Main.antt"),
        antt_terms::StackBudget::UNLIMITED,
    );
    let first = super::entry::printed(path, OWN_TWO, stack, None, false).expect("it is driven");
    assert_eq!(first.print.text, OWN_TWO);
    assert_eq!(reads_back(path, &first, true, stack, None), Ok(()));
}

/// An item that a stated module passes on is written behind that module's name, and by its whole path where a name that cannot give way hides the module's.
#[test]
fn an_item_behind_a_modules_name_that_is_hidden_for_good_is_written_whole() {
    let face = "mod Core\npub from lib.F.Core use two\n";
    for (hider, written) in [("x", "F.two"), ("F", "lib.F.two")] {
        let mut c = Citing::over("", &[("lib.F", face)], &[("lib.F.Core", LOW)]);
        c.headed(&[], &[stated("lib.F")]);
        let two = c.item("lib.F", "two");
        let (x, block) = c.block_over(hider, BinderKind::Implicit);
        c.h.define_under(&[&block], ("y", false), |h, g| {
            let v = Var::given(&mut h.names, &nm("v"), BY, AT).expect("a name");
            let (dom, cod) = (g.local(x, AT), g.universe(Level::num(1), AT));
            let body = g.global(two, AT);
            (arrow(g, dom, cod), g.lam(vec![LamBind::Name(v)], body, AT))
        });
        let text = c.printed();
        assert!(text.ends_with(&format!("y = λ v. {written}\n")), "{text}");
    }
}

/// A call that is the tactic's name alone has the call's type laid at that name, or the tactic's account if it gives one.
#[test]
fn a_bare_call_of_a_tactic_has_a_type_in_the_print() {
    const TEXT: &str = "f : (A : Type 0) → A → A\nf A a = assumption\n";
    let (path, stack) = (
        std::path::Path::new("Main.antt"),
        antt_terms::StackBudget::UNLIMITED,
    );
    let first = super::entry::printed(path, TEXT, stack, None, false).expect("it is driven");
    assert_eq!(reads_back(path, &first, true, stack, None), Ok(()));
    let compared = types_agree(TEXT, &first.print, &first.recorded, true);
    assert!(compared.is_ok(), "{compared:?}");
}

/// A module may have a constructor under the name of ANOTHER constructor of its type, and stated lines may bring that module and the type under one name. Behind
/// that name the type's own constructors are read, so neither constructor is written by the module's row for it.
#[test]
fn a_constructor_is_not_written_by_a_row_that_gives_it_the_name_of_another() {
    let d = "pub data T : Type 0 where\n  a b : T\n";
    let m = "pub from c.D use T.a as b, T.b as a\n";
    let mut c = Citing::of(&[("c.D", d), ("c.M", m)]);
    let stated = |path: &str, rename: Option<&str>| UseLine {
        applied: Default::default(),
        path: path.to_string(),
        rename: rename.map(nm),
        public: false,
        unfoldable: false,
        at: AT,
        form: None,
    };
    c.headed(&[], &[stated("c.M", None), stated("c.D.T", Some("M"))]);
    let (t, a, b) = (c.item("c.D", "T"), c.item("c.D", "a"), c.item("c.D", "b"));
    for (name, con) in [("first", a), ("second", b)] {
        c.h.define((name, false), |_, g| {
            (g.global(t, AT), g.constructor_ref(vec![con], AT))
        });
    }
    // (that each reads back to the constructor that was built is asked by `printed`)
    let text = c.printed();
    assert!(
        text.contains("first = D.a") && text.contains("second = D.b"),
        "{text}"
    );
}

/// A header names a module once. So what a module passes on is written behind the name that a stated line gives that module, with no line more.
#[test]
fn a_stated_name_for_a_module_serves_what_the_module_passes_on() {
    let front = "pub from lib.Nat use ℕ\n";
    let mut c = Citing::over("", &[("lib.Front", front)], &[("lib.Nat", NAT)]);
    let stated = UseLine {
        applied: Default::default(),
        path: "lib.Front".to_string(),
        rename: Some(nm("F")),
        public: false,
        unfoldable: false,
        at: AT,
        form: None,
    };
    c.headed(&[], &[stated]);
    let nat = c.item("lib.Front", "ℕ");
    c.h.define(("T", false), |_, g| {
        (g.universe(Level::num(0), AT), g.global(nat, AT))
    });
    assert_eq!(
        c.printed(),
        "use lib.Front as F\n\nabbrev pub T : Type 0\nT = F.ℕ\n"
    );
}

/// Two constructors of one module that share a spelling have one whole name. Each is written behind its own type.
#[test]
fn constructors_that_share_a_spelling_are_told_apart_by_their_types() {
    let two = "pub data A : Type 0 where\n  nil : A\n\npub data B : Type 0 where\n  nil : B\n";
    let mut c = Citing::of(&[("lib.Two", two)]);
    let (a, b) = (c.item("lib.Two", "A"), c.item("lib.Two", "B"));
    let nils: Vec<GlobalId> = (c.h.entry.named("lib.Two", &nm("nil")).iter())
        .map(|row| row.global)
        .collect();
    assert_eq!(nils.len(), 2);
    for (name, ty, nil) in [("x", a, nils[0]), ("y", b, nils[1])] {
        c.h.define((name, false), |_, g| {
            (g.global(ty, AT), g.constructor_ref(vec![nil], AT))
        });
    }
    let text = c.printed();
    assert!(
        text.contains("x = Two.A.nil") && text.contains("y = Two.B.nil"),
        "{text}"
    );
}

/// A name that an `open` line brings is a name of the module's own; so is the one name of a module's path, where the module declares it; and a
/// module whose last name needs an escape gets a line like any other.
#[test]
fn a_modules_name_in_the_print_meets_odd_names() {
    // the path is one name, and the module declares that name: the line begins behind `package.`, out of the declaration's reach
    let mut c = Citing::of(&[("Low", LOW)]);
    let two = c.item("Low", "two");
    c.cites("c", two);
    c.cites("Low", two);
    let text = c.printed();
    assert!(
        text.contains("use package.Low as Low'\n") && text.contains("c = Low'.two"),
        "{text}"
    );
    // the path is one name, and nothing else is spelled so
    let mut c = Citing::of(&[("Low", LOW)]);
    let two = c.item("Low", "two");
    c.cites("c", two);
    let text = c.printed();
    assert!(
        text.contains("use Low\n") && text.contains("c = Low.two"),
        "{text}"
    );
    // a last name that a text writes with an escape, primed or not (Rattle's `pub fn __x() {}`)
    for module in ["lib.a__b", "lib.__x"] {
        let mut c = Citing::of(&[(module, LOW)]);
        let two = c.item(module, "two");
        c.cites("c", two);
        let text = c.printed();
        assert!(text.contains(&format!("use {module}\n")), "{text}");
    }
    // two modules of one last name, which has a reserved word before its `_`: the primed name is no operator's, and the print reads back
    let mut c = Citing::of(&[("lib.data_types", LOW), ("more.data_types", LOW)]);
    let (first, second) = (
        c.item("lib.data_types", "two"),
        c.item("more.data_types", "two"),
    );
    c.cites("c", first);
    c.cites("d", second);
    let text = c.printed();
    assert!(text.contains("data_types'"), "{text}");
}

#[test]
fn seventy_modules_of_one_last_name_get_a_line_each() {
    let names: Vec<String> = (0..70).map(|n| format!("lib{n}.Low")).collect();
    let modules: Vec<(&str, &str)> = names.iter().map(|name| (&**name, LOW)).collect();
    let mut c = Citing::of(&modules);
    for (n, name) in names.iter().enumerate() {
        let two = c.item(name, "two");
        c.cites(&format!("c{n}"), two);
    }
    let text = c.printed();
    assert!(text.contains(" as Low'69\n"), "{text}");
}

/// Two modules of one last name that holds a `_` and is shaped like an operator's. The alias stands in marks on the print's own line, since it is one atom. Before a
/// dot it stands bare: a reader looks the first name of a path up among the modules with its marks dropped.
#[test]
fn a_primed_alias_that_holds_an_underscore_stands_in_marks_on_its_line_alone() {
    let mut c = Citing::of(&[("lib.count_down", LOW), ("more.count_down", LOW)]);
    let (first, second) = (
        c.item("lib.count_down", "two"),
        c.item("more.count_down", "two"),
    );
    c.cites("c", first);
    c.cites("d", second);
    let text = c.printed();
    assert!(
        text.contains("use more.count_down as count_down'\n")
            && text.contains("c = count_down.two")
            && text.contains("d = count_down'.two"),
        "{text}"
    );
}

/// `Type 0 → Type 1`, `λ binder. item`.
fn under_a_binder(
    h: &mut Host,
    g: &mut Group<'static>,
    binder: &str,
    item: GlobalId,
) -> (Node, Node) {
    let x = Var::given(&mut h.names, &nm(binder), BY, AT).expect("a name");
    let (a, b) = (g.universe(Level::num(0), AT), g.universe(Level::num(1), AT));
    let body = g.global(item, AT);
    (arrow(g, a, b), g.lam(vec![LamBind::Name(x)], body, AT))
}

/// A variable that is spelled like the first name of a path hides the module, and gives way. An operator's name with those parts hides nothing, and stays.
#[test]
fn a_variable_that_hides_a_modules_name_gives_way() {
    for (module, binder, written) in [
        ("data_types", "data_types", "λ data_types'. data_types.two"),
        ("count_down", "count◌down", "λ count◌down. count_down.two"),
    ] {
        // (the module states the line, so its name for the module cannot give way)
        let path = format!("lib.{module}");
        let mut c = Citing::of(&[(&path, LOW)]);
        c.headed(&[], &[stated(&path)]);
        let two = c.item(&path, "two");
        c.h.define(("f", false), |h, g| under_a_binder(h, g, binder, two));
        let text = c.printed();
        assert!(text.contains(written), "{binder}: {text}");
    }
}

/// Where the print itself chooses the module's name, it chooses one that is free of every name in the module, variables too: there the module's name gives way.
#[test]
fn a_modules_name_that_the_print_chose_gives_way_to_a_variable() {
    let mut c = Citing::of(&[("lib.data_types", LOW)]);
    let two = c.item("lib.data_types", "two");
    c.h.define(("f", false), |h, g| under_a_binder(h, g, "data_types", two));
    let text = c.printed();
    assert!(
        text.contains("use lib.data_types as data_types'\n")
            && text.contains("λ data_types. data_types'.two"),
        "{text}"
    );
}

/// An atom that holds a `_` is one part of an operator's name, `a_b` of `◌a_b◌`. No text may bind a part of an operator in scope, so a variable of that name gives way.
#[test]
fn a_part_of_an_operator_may_hold_an_underscore() {
    let mut h = Host::over("");
    h.define(("◌a_b◌", false), |h, g| {
        let [x, y] = ["x", "y"].map(|n| Var::given(&mut h.names, &nm(n), BY, AT).expect("a name"));
        let [a, b, c] = [(); 3].map(|()| g.universe(Level::num(0), AT));
        let to = arrow(g, b, c);
        let body = g.local(x, AT);
        (
            arrow(g, a, to),
            g.lam(vec![LamBind::Name(x), LamBind::Name(y)], body, AT),
        )
    });
    h.define(("f", false), |h, g| {
        let x = Var::given(&mut h.names, &nm("a_b"), BY, AT).expect("a name");
        let (a, b) = (g.universe(Level::num(0), AT), g.universe(Level::num(0), AT));
        let body = g.local(x, AT);
        (arrow(g, a, b), g.lam(vec![LamBind::Name(x)], body, AT))
    });
    let text = h.printed().text;
    assert!(text.contains("λ a_b'. a_b'"), "{text}");
}

/// What is chosen does not hang on the order in which the items are handed over.
#[test]
fn the_prints_own_lines_do_not_hang_on_the_order_of_what_is_wanted() {
    use crate::print::{Header, Wanted, lines};
    let wanted = |turned: bool| {
        let mut all: Vec<Wanted> = [("a.M", "x"), ("b.M", "y"), ("b.M", "◌+◌"), ("a.M", "◌+◌")]
            .into_iter()
            .zip(0..)
            .map(|((module, rest), k)| Wanted {
                item: GlobalId(k),
                whole: format!("{module}.{rest}").into(),
                place: format!("{module}.{rest}").into(),
                kind: crate::scope::GlobalKind::Def,
                module: module.into(),
                rest: rest.to_string(),
                behind_its_type: false,
                fixity: Some(Fixity {
                    assoc: Assoc::Left,
                    level: 6,
                }),
                applied: rest == "◌+◌",
                in_a_section: false,
                alone_in_a_section: false,
                named: true,
                shared: None,
                looked_up: false,
                instance: false,
            })
            .collect();
        if turned {
            all.reverse();
        }
        all
    };
    let said = |turned: bool| {
        let header = Header {
            stated: &[],
            path: &str::to_string,
            taken: &|name| name == "taken",
            heads_a_whole_name: &|_| false,
            shared: &[],
            means: &|_, _| false,
        };
        let (lines, (mut texts, _)) = lines(wanted(turned), &[], &header);
        let lines: Vec<_> = (lines.iter())
            .map(|l| (l.leaf.path.clone(), l.leaf.rename.clone()))
            .collect();
        texts.sort();
        (lines, texts)
    };
    assert_eq!(said(false), said(true));
    let path = |p: &str, rename: Option<&str>| (p.to_string(), rename.map(nm));
    assert_eq!(
        said(false).0,
        [
            path("a.M", None),
            path("a.M.◌+◌", None),
            path("b.M", Some("M'"))
        ]
    );
}

/// Makes `leaf`, which brings an item, bring it under the name `rename`.
fn rename_item(leaf: &mut crate::session::entry::GuestUse, rename: &str) {
    leaf.brings = crate::session::entry::GuestBrings::Item {
        rename: Some(nm(rename)),
    };
}

/// What a host lends with a stretch of text: the names `using` of `module`, or, if `using` is empty, `module [as alias]`.
fn lent(module: &str, alias: Option<&str>, using: &[&str]) -> GuestScope<'static> {
    let tree = match (alias, using) {
        (None, []) => module.to_string(),
        (Some(alias), []) => format!("{module} as {alias}"),
        (None, names) => format!("{module}.{{{}}}", names.join(", ")),
        (Some(_), _) => unreachable!("a leaf brings the module or a name of it"),
    };
    GuestScope {
        uses: super::leaves(&[&tree]),
        ..GuestScope::default()
    }
}

/// What an author's words take from the scope that their host lent with them is written as the print writes it anywhere: an operator that is applied is brought bare under
/// its own name, whatever the host lent it as, and the rest stands behind its module's name.
#[test]
fn the_names_in_an_authors_words_are_written_as_the_print_writes_them() {
    for (text, lent_as, written) in [
        ("suc  zero + zero", "◌+◌", "Nat.suc Nat.zero + Nat.zero"),
        (
            "suc  zero plus zero",
            "◌plus◌",
            "Nat.suc Nat.zero + Nat.zero",
        ),
    ] {
        let mut c = Citing::over(text, &[("lib.Nat", NAT)], &[]);
        let nat = c.item("lib.Nat", "ℕ");
        let mut scope = lent("lib.Nat", None, &["zero", "suc", "◌+◌"]);
        rename_item(&mut scope.uses[2], lent_as);
        c.h.define(("one", false), |h, g| {
            let body = (h.entry).term(&mut h.names, g, Span::new(0, text.len()), &scope);
            (g.global(nat, AT), body.expect("it reads"))
        });
        assert_eq!(
            c.printed(),
            format!(
                "{OWN}use lib.Nat\nfrom lib.Nat use ◌+◌\n\n-- in `one` its author wrote:\n--   {text}\nabbrev pub one : Nat.ℕ\none = {written}\n"
            )
        );
    }
}

/// The plug-in of the root `K`, whose one module `K.Main` exports the syntax `⟦◌⟧` and is filled over a text. It declares `⟦k⟧`, and then
/// `c`, whose body antt reads from the text; for each use of the syntax there it builds the name `⟦k⟧`, which it knows only while it fills.
#[derive(Default)]
struct Brackets {
    built: crate::tests::cells::Cell<Option<GlobalId>>,
    /// the module is filled over [`JOINED`], and declares `◌&◌` too, which it lends as `_and_`; `c` is of the type `Type 1`
    joined: bool,
}

const CLAUSE: &str = "λ _. -- the uses stand below\n  (⟦ k() ⟧,\n   ⟦ k() ⟧)";
const JOINED: &str = "⟦ k() ⟧ and  ◌and◌ ⟦ k() ⟧ ⟦ k() ⟧";

impl Plugin for Brackets {
    fn root(&self) -> &str {
        "K"
    }
    fn describe(&self) -> String {
        BY.into()
    }
    fn children(&self, name: &str) -> Option<Vec<Child>> {
        let main = Child {
            name: "Main".to_string(),
            public: true,
        };
        Some(if name == "K" { vec![main] } else { Vec::new() })
    }
    fn module(&self, name: &str) -> Result<PluginModule, String> {
        match name {
            "K.Main" => Ok(PluginModule {
                built: Some(BuiltModule {
                    stretches: vec![crate::plugin::Stretch::at_the_margin(
                        if self.joined { JOINED } else { CLAUSE },
                        crate::span::Handle(0),
                    )],
                    ..BuiltModule::default()
                }),
                syntax: vec!["⟦◌⟧".to_string()],
                identity: String::new(),
                keeps_its_imports: false,
            }),
            _ => Err(format!("no module `{name}`")),
        }
    }
    fn build(&self, at: &Bracket<'_>, cx: &mut Scope<'_, '_, '_>) -> Result<Node, Refusal> {
        match self.built.get() {
            Some(k) => Ok(cx.group().global(k, at.body)),
            None => Err(Refusal::new(at.body, "no module is being filled")),
        }
    }
    fn format(&self, at: &Bracket<'_>, _: &mut FmtScope<'_>) -> Result<String, Refusal> {
        Ok(at.text().into())
    }
    fn fill<'t>(
        &self,
        _: &str,
        mut m: Filling<'_, 't>,
        mut names: NameTable<'_, 't>,
    ) -> Result<(), Refusal> {
        let mut b = m.builder();
        // ⟦k⟧ : Type 1, ⟦k⟧ = Type 0
        let mut g = b.group(&[], &[]);
        let (ty, body) = (g.universe(Level::num(1), AT), g.universe(Level::num(0), AT));
        g.clause(Lhs::Alias, body, Vec::new(), AT);
        let k = names.given(&nm("⟦k⟧"), BY, AT)?;
        let k = m.submit(&names, &g.function(k, ty).expect("closes")).minted[0].1;
        // c : Type 0 → Type 1 × Type 1, c = the clause
        let mut scope = GuestScope {
            uses: super::leaves(&["K.Main.{syntax ⟦◌⟧}"]),
            ..GuestScope::default()
        };
        let of = |g: &mut Group<'t>, level| Bind::Domain {
            kind: BinderKind::Explicit,
            ty: g.universe(Level::num(level), AT),
            marker: AT,
        };
        if self.joined {
            // _&_ : Type 1 → Type 1 → Type 1, _&_ = λ a b. a; c : Type 1, c = the two uses joined
            let mut g = b.group(&[], &[]);
            let a = Var::generated(&mut names, &nm("a"), BY, AT).expect("a hint");
            let other = Var::generated(&mut names, &nm("b"), BY, AT).expect("a hint");
            let body = g.local(a, AT);
            let body = g.lam(vec![LamBind::Name(a), LamBind::Name(other)], body, AT);
            let (doms, cod) = (
                vec![of(&mut g, 1), of(&mut g, 1)],
                g.universe(Level::num(1), AT),
            );
            let ty = g.pi(doms, cod, AT);
            g.clause(Lhs::Alias, body, Vec::new(), AT);
            let and = names.given(&nm("◌&◌"), BY, AT)?;
            let and = m
                .submit(&names, &g.function(and, ty).expect("closes"))
                .minted[0]
                .1;
            let fixity = Fixity {
                assoc: Assoc::Left,
                level: 5,
            };
            (scope.globals).push(crate::scope::Import::lent(&nm("◌and◌"), and, Some(fixity)));
            let mut g = b.group(&[], &[]);
            self.built.set(Some(k));
            let body = m.term(&mut names, &mut g, Span::new(0, JOINED.len()), &scope);
            self.built.set(None);
            let ty = g.universe(Level::num(1), AT);
            g.clause(Lhs::Alias, body?, Vec::new(), AT);
            let c = names.given(&nm("c"), BY, AT)?;
            m.submit(&names, &g.function(c, ty).expect("closes"));
            return Ok(());
        }
        let mut g = b.group(&[], &[]);
        self.built.set(Some(k));
        let body = m.term(&mut names, &mut g, Span::new(0, CLAUSE.len()), &scope);
        self.built.set(None);
        let (dom, both) = (of(&mut g, 0), vec![of(&mut g, 1), of(&mut g, 1)]);
        let cod = g.times(both, AT);
        let ty = g.pi(vec![dom], cod, AT);
        g.clause(Lhs::Alias, body?, Vec::new(), AT);
        let c = names.given(&nm("c"), BY, AT)?;
        m.submit(&names, &g.function(c, ty).expect("closes"));
        Ok(())
    }
}

/// A use of a plug-in's syntax in an author's words is written as what the plug-in built for it, as the tree has it: its bytes would have the plug-in
/// build again, at another place of another text: here with no module being filled, which this plug-in refuses. So the print needs
/// no syntax, and is read back with no plug-in at all.
#[test]
fn what_a_plug_in_built_stands_in_the_place_of_the_use() {
    antt_terms::with_large_stack(|stack| {
        let plugins = Plugins::new(vec![Arc::new(Brackets::default())]).expect("one");
        let inner = Box::new(MemoryModules(Map::default()));
        let mut resolve = WithPlugins::new(inner, plugins).expect("each root is a library");
        let names = ["K.Main".to_string()];
        let printed = print_modules(&names, &mut resolve, CheckOptions::on(stack)).expect("opens");
        let [(_, print)] = &printed.prints[..] else {
            panic!("one is filled: {:?}", printed.prints);
        };
        assert_eq!(
            print.text,
            "abbrev pub ⟦k⟧ : Type 1\n⟦k⟧ = Type 0\n\n-- in `c` its author wrote:\n--   λ _. -- the uses stand below\n--     (⟦ k() ⟧,\n--      ⟦ k() ⟧)\nabbrev pub c : Type 0 → Type 1 × Type 1\nc = λ _. (⟦k⟧, ⟦k⟧)\n"
        );
        let main = [("Main".to_string(), print.text.clone())];
        let mut resolve = MemoryModules(main.into_iter().collect());
        let read = check_modules(&["Main".to_string()], &mut resolve, CheckOptions::on(stack));
        let read = read.expect("it opens");
        let read = read.module("Main").expect("reported");
        assert!(read.stopped.is_none() && read.decls.iter().all(|d| d.status == Status::Admitted));
    });
}

/// So too where the use is an operand: of the module's own `◌&◌`, which the host lent the author as `_and_`.
#[test]
fn what_a_plug_in_built_stands_in_the_place_of_a_use_that_is_an_operand() {
    antt_terms::with_large_stack(|stack| {
        let joined = Brackets {
            joined: true,
            ..Brackets::default()
        };
        let plugins = Plugins::new(vec![Arc::new(joined)]).expect("one");
        let inner = Box::new(MemoryModules(Map::default()));
        let mut resolve = WithPlugins::new(inner, plugins).expect("each root is a library");
        let names = ["K.Main".to_string()];
        let printed = print_modules(&names, &mut resolve, CheckOptions::on(stack)).expect("opens");
        let [(_, print)] = &printed.prints[..] else {
            panic!("one is filled: {:?}", printed.prints);
        };
        // (the other uses stand deeper in their operand, an ordinary application, which ends with one)
        let words: Vec<&str> = print
            .text
            .rsplit_once("c = ")
            .expect("c")
            .1
            .split_whitespace()
            .collect();
        assert_eq!(words.join(" "), "◌&◌ ⟦k⟧ (◌&◌ ⟦k⟧ ⟦k⟧)", "{}", print.text);
        let main = [("Main".to_string(), print.text.clone())];
        let mut resolve = MemoryModules(main.into_iter().collect());
        let read = check_modules(&["Main".to_string()], &mut resolve, CheckOptions::on(stack));
        let read = read.expect("it opens");
        let read = read.module("Main").expect("reported");
        assert!(
            read.stopped.is_none() && read.decls.iter().all(|d| d.status == Status::Admitted),
            "{}",
            print.text
        );
    });
}

const DO: &str = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ninfixl 1 ◌>>=◌\nabbrev pub ◌>>=◌ : ℕ → (ℕ → ℕ) → ℕ\nm >>= f = f m\n\ninfixl 1 ◌>>◌\nabbrev pub ◌>>◌ : ℕ → ℕ → ℕ\nm >> n = n\n";

/// A `do` block of an author's stands for `◌>>=◌` and `◌>>◌`, which it does not write, and is gone from the tree. The print writes it as a block again,
/// however its author laid it out; lines of the print's own bring the two names, which the block looks up bare.
#[test]
fn what_was_a_do_block_is_written_as_one() {
    for text in [
        // (Rattle's `ensures { do w ← ⟦s⟧; returns … }`)
        "do x ← zero; zero; suc x",
        "      do x ← zero\n         zero\n         suc x",
        "            do\n  x ← zero\n  zero\n  suc x",
    ] {
        let mut c = Citing::over(text, &[("lib.Do", DO)], &[]);
        let nat = c.item("lib.Do", "ℕ");
        let scope = lent("lib.Do", None, &["zero", "suc", "◌>>=◌", "◌>>◌"]);
        let from = text.find("do").expect("it has one");
        c.h.define(("one", false), |h, g| {
            let body = (h.entry).term(&mut h.names, g, Span::new(from, text.len()), &scope);
            (g.global(nat, AT), body.expect("it reads"))
        });
        let print = c.printed();
        let lines = format!("{OWN}use lib.Do\nfrom lib.Do use ◌>>=◌, ◌>>◌\n");
        let written = "one = do x ← Do.zero; Do.zero; Do.suc x\n";
        assert!(
            print.starts_with(&lines) && print.ends_with(written),
            "{print}"
        );
    }
}

/// A section in a stretch writes an operator by one token, which holds the places that it leaves open.
#[test]
fn a_section_in_a_stretch_brings_its_operator() {
    let mut c = Citing::over("(zero +◌) zero", &[("lib.Nat", NAT)], &[]);
    let nat = c.item("lib.Nat", "ℕ");
    let scope = lent("lib.Nat", None, &["zero", "◌+◌"]);
    c.h.define(("none", false), |h, g| {
        let body = (h.entry).term(&mut h.names, g, Span::new(0, 16), &scope);
        (g.global(nat, AT), body.expect("it reads"))
    });
    let print = c.printed();
    assert!(print.contains("from lib.Nat use ◌+◌\n"), "{print}");
}

/// A name that an author wrote and that no text of the module could make mean its item: a spelling of which the module declares a part; an item of the module's own that the
/// host lent under another name; a spelling that two authors' texts use for two things. The tree has the items, and each is written as the print writes it.
#[test]
fn a_name_that_only_its_hosts_scope_could_give_is_written_as_the_print_writes_it() {
    // `max_sig` would make `sig` a part of an operator's name, and the module declares `sig`
    let mut c = Citing::over("suc  max_sig", &[("lib.Nat", NAT)], &[]);
    let (nat, zero) = (c.item("lib.Nat", "ℕ"), c.item("lib.Nat", "zero"));
    c.h.define(("sig", false), |_, g| {
        (g.global(nat, AT), g.constructor_ref(vec![zero], AT))
    });
    let mut scope = lent("lib.Nat", None, &["suc", "zero"]);
    rename_item(&mut scope.uses[1], "max_sig");
    c.h.define(("one", false), |h, g| {
        let body = (h.entry).term(&mut h.names, g, Span::new(0, 12), &scope);
        (g.global(nat, AT), body.expect("it reads"))
    });
    let print = c.printed();
    assert!(print.ends_with("one = Nat.suc Nat.zero\n"), "{print}");
    let said = "-- in `one` its author wrote:\n\
                --   suc  max_sig\nabbrev pub one";
    assert!(print.contains(said), "{print}");
    // the module's own `none`, lent as `y`
    let mut c = Citing::over("suc y", &[("lib.Nat", NAT)], &[]);
    let (nat, zero) = (c.item("lib.Nat", "ℕ"), c.item("lib.Nat", "zero"));
    let none = c.h.define(("none", false), |_, g| {
        (g.global(nat, AT), g.constructor_ref(vec![zero], AT))
    });
    let mut scope = lent("lib.Nat", None, &["suc"]);
    (scope.globals).push(crate::scope::Import::lent(&nm("y"), none, None));
    c.h.define(("one", false), |h, g| {
        let body = (h.entry).term(&mut h.names, g, Span::new(0, 5), &scope);
        (g.global(nat, AT), body.expect("it reads"))
    });
    let print = c.printed();
    assert!(print.ends_with("one = Nat.suc none\n"), "{print}");
    // several such names in one text
    let mut c = Citing::over("y plus (z plus y)", &[("lib.Nat", NAT)], &[]);
    let (nat, zero) = (c.item("lib.Nat", "ℕ"), c.item("lib.Nat", "zero"));
    let [none, naught] = ["none", "naught"].map(|name| {
        c.h.define((name, false), |_, g| {
            (g.global(nat, AT), g.constructor_ref(vec![zero], AT))
        })
    });
    let mut scope = lent("lib.Nat", None, &["◌+◌"]);
    rename_item(&mut scope.uses[0], "◌plus◌");
    (scope.globals).push(crate::scope::Import::lent(&nm("y"), none, None));
    (scope.globals).push(crate::scope::Import::lent(&nm("z"), naught, None));
    c.h.define(("sum", false), |h, g| {
        let body = (h.entry).term(&mut h.names, g, Span::new(0, 17), &scope);
        (g.global(nat, AT), body.expect("it reads"))
    });
    let print = c.printed();
    assert!(print.ends_with("sum = none + (naught + none)\n"), "{print}");
    // `y` is `zero` in one stretch, and `one` of another module in the next
    let other = "from lib.Nat use ℕ, zero, suc\n\nabbrev pub one : ℕ\none = suc zero\n";
    let mut c = Citing::over("suc y", &[("lib.Nat", NAT), ("lib.Other", other)], &[]);
    let nat = c.item("lib.Nat", "ℕ");
    for (name, module, item) in [("a", "lib.Nat", "zero"), ("b", "lib.Other", "one")] {
        let mut scope = lent("lib.Nat", None, &["suc"]);
        scope.uses.extend(lent(module, None, &[item]).uses);
        rename_item(&mut scope.uses[1], "y");
        c.h.define((name, false), |h, g| {
            let body = (h.entry).term(&mut h.names, g, Span::new(0, 5), &scope);
            (g.global(nat, AT), body.expect("it reads"))
        });
    }
    let print = c.printed();
    assert!(!print.contains(" as y\n"), "{print}");
    assert!(
        print.contains("a = Nat.suc Nat.zero\n") && print.contains("b = Nat.suc Other.one\n"),
        "{print}"
    );
}

/// What a `do` block of an author's looked up, and an operator that the host lent under a plain name, are written by what they are called at home.
#[test]
fn what_a_host_lent_under_other_names_is_written_by_its_own() {
    let home = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nabbrev pub bind : ℕ → (ℕ → ℕ) → ℕ\nbind m f = f m\n\nabbrev pub then : ℕ → ℕ → ℕ\nthen m n = n\n\ninfixl 6 ◌+◌\nabbrev pub ◌+◌ : ℕ → ℕ → ℕ\nm + n = n\n";
    let text = "do x ← zero; zero; plus x x";
    let mut c = Citing::over(text, &[("lib.Home", home)], &[]);
    let nat = c.item("lib.Home", "ℕ");
    let mut scope = lent("lib.Home", None, &["zero", "bind", "then", "◌+◌"]);
    for (k, rename) in [(1, "◌>>=◌"), (2, "◌>>◌"), (3, "plus")] {
        rename_item(&mut scope.uses[k], rename);
    }
    c.h.define(("one", false), |h, g| {
        let body = (h.entry).term(&mut h.names, g, Span::new(0, text.len()), &scope);
        (g.global(nat, AT), body.expect("it reads"))
    });
    let print = c.printed();
    let written = "one = Home.bind Home.zero λ x. Home.then Home.zero (Home.◌+◌ x x)\n";
    assert!(print.ends_with(written), "{print}");
}

/// A `do` block of an author's that is itself applied, whose `◌>>◌` the scope checker places at its first statement.
#[test]
fn what_was_a_do_block_that_is_applied_reads_back() {
    let then = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ninfixl 1 ◌>>◌\nabbrev pub ◌>>◌ : ℕ → (ℕ → ℕ) → ℕ → ℕ\nm >> f = f\n";
    let text = "(do zero; suc) zero";
    let mut c = Citing::over(text, &[("lib.Then", then)], &[]);
    let nat = c.item("lib.Then", "ℕ");
    let scope = lent("lib.Then", None, &["zero", "suc", "◌>>◌"]);
    c.h.define(("one", false), |h, g| {
        let body = (h.entry).term(&mut h.names, g, Span::new(0, text.len()), &scope);
        (g.global(nat, AT), body.expect("it reads"))
    });
    let print = c.printed();
    assert!(
        print.ends_with("one = Then.◌>>◌ Then.zero Then.suc Then.zero\n"),
        "{print}"
    );
}

/// A binder around an author's words is respelled for the sake of what the words cite. In the host's scope `zero` meant the item, since the host did not lend the binder; in
/// the print the binder has a name, which must not be that one. So too where other words of an author's cite the binder by that name.
#[test]
fn a_binder_around_an_authors_words_is_respelled_for_an_item_that_they_cite() {
    // (the header states the name)
    let mut c = Citing::over("suc zero", &[("lib.Nat", NAT)], &[]);
    let stated = |path: &str| UseLine {
        applied: Default::default(),
        path: path.to_string(),
        rename: None,
        public: false,
        unfoldable: false,
        at: AT,
        form: None,
    };
    c.headed(&[], &[stated("lib.Nat.zero"), stated("lib.Nat.suc")]);
    let nat = c.item("lib.Nat", "ℕ");
    let scope = lent("lib.Nat", None, &["zero", "suc"]);
    c.h.define(("f", false), |h, g| {
        let hinted = Var::generated(&mut h.names, &nm("zero"), BY, AT).expect("a hint");
        let body = (h.entry).term(&mut h.names, g, Span::new(0, 8), &scope);
        let (dom, cod) = (g.global(nat, AT), g.global(nat, AT));
        let body = body.expect("it reads");
        (
            arrow(g, dom, cod),
            g.lam(vec![LamBind::Name(hinted)], body, AT),
        )
    });
    let print = c.printed();
    assert!(print.ends_with("f = λ zero'. suc zero\n"), "{print}");
    // behind a name for its module, which a binder is spelled like
    let mut c = Citing::over("N.suc N.zero", &[("lib.Nat", NAT)], &[]);
    c.headed(
        &[],
        &[UseLine {
            rename: Some(nm("N")),
            ..stated("lib.Nat")
        }],
    );
    let nat = c.item("lib.Nat", "ℕ");
    let scope = lent("lib.Nat", Some("N"), &[]);
    c.h.define(("f", false), |h, g| {
        let hinted = Var::generated(&mut h.names, &nm("N"), BY, AT).expect("a hint");
        let body = (h.entry).term(&mut h.names, g, Span::new(0, 12), &scope);
        let (dom, cod) = (g.global(nat, AT), g.global(nat, AT));
        let body = body.expect("it reads");
        (
            arrow(g, dom, cod),
            g.lam(vec![LamBind::Name(hinted)], body, AT),
        )
    });
    let print = c.printed();
    assert!(print.ends_with("f = λ N'. N.suc N.zero\n"), "{print}");
    // one stretch cites the binder as `zero`, another means the item by `zero`: in either order
    for binder_first in [true, false] {
        let mut c = Citing::over("zero", &[("lib.Nat", NAT)], &[]);
        c.headed(&[], &[stated("lib.Nat.zero")]);
        let (nat, plus) = (c.item("lib.Nat", "ℕ"), c.item("lib.Nat", "◌+◌"));
        c.h.define(("f", false), |h, g| {
            let x = Var::given(&mut h.names, &nm("zero"), BY, AT).expect("a name");
            let the_binder = GuestScope {
                locals: vec![(nm("zero"), x)],
                ..GuestScope::default()
            };
            let first = (h.entry).term(&mut h.names, g, Span::new(0, 4), &the_binder);
            let the_item = lent("lib.Nat", None, &["zero"]);
            let second = (h.entry).term(&mut h.names, g, Span::new(0, 4), &the_item);
            let (first, second) = (first.expect("it reads"), second.expect("it reads"));
            let (first, second) = match binder_first {
                true => (first, second),
                false => (second, first),
            };
            let sum = g.global(plus, AT);
            let sum = g.app(sum, Argument::Explicit(first), AT);
            let sum = g.app(sum, Argument::Explicit(second), AT);
            let (dom, cod) = (g.global(nat, AT), g.global(nat, AT));
            (arrow(g, dom, cod), g.lam(vec![LamBind::Name(x)], sum, AT))
        });
        let print = c.printed();
        let said = "-- in `f` its author wrote:\n--   zero\n";
        assert!(print.contains(said), "{binder_first}: {print}");
    }
}

/// An operator that an author applies in operator form, under a spelling that only the host's scope could give, is written under its own name: wherever the application
/// stands, whatever stands in it (a comment, which runs to its line's end or may hold a parenthesis), and also where the operator's own name cannot be
/// brought bare.
#[test]
fn an_operator_that_only_its_hosts_scope_could_spell_so_is_written_by_its_own_name() {
    // the module declares `plus`, so no line may bring `_plus_`; `taken`: what else the module declares
    let printed = |text: &'static str, taken: &[&str]| {
        let mut c = Citing::over(text, &[("lib.Nat", NAT)], &[]);
        let (nat, zero) = (c.item("lib.Nat", "ℕ"), c.item("lib.Nat", "zero"));
        for name in ["plus"].iter().chain(taken) {
            c.h.define((name, false), |_, g| {
                (g.global(nat, AT), g.constructor_ref(vec![zero], AT))
            });
        }
        let mut scope = lent("lib.Nat", None, &["zero", "suc", "◌+◌"]);
        rename_item(&mut scope.uses[2], "◌plus◌");
        c.h.define(("n", false), |h, g| {
            let body = (h.entry).term(&mut h.names, g, Span::new(0, text.len()), &scope);
            (g.global(nat, AT), body.expect("it reads"))
        });
        let print = c.printed();
        let said = "-- in `n` its author wrote:\n";
        assert!(print.contains(said), "{print}");
        let body = print.rsplit_once("n = ").expect("the last declaration").1;
        body.to_string()
    };
    for (text, written) in [
        (
            "suc  zero plus (zero plus  zero)",
            "Nat.suc Nat.zero + (Nat.zero + Nat.zero)\n",
        ),
        ("(suc zero) plus zero", "Nat.suc Nat.zero + Nat.zero\n"),
        ("suc (zero plus zero)", "Nat.suc (Nat.zero + Nat.zero)\n"),
        (
            "suc zero plus zero plus zero",
            "Nat.suc Nat.zero + Nat.zero + Nat.zero\n",
        ),
        (
            "suc zero -- one\n  plus zero",
            "Nat.suc Nat.zero + Nat.zero\n",
        ),
        (
            "suc zero {- one -} plus zero",
            "Nat.suc Nat.zero + Nat.zero\n",
        ),
    ] {
        assert_eq!(printed(text, &[]), written, "{text}");
    }
    assert_eq!(
        printed("suc  zero plus (suc zero)", &["◌+◌"]),
        "Nat.◌+◌ (Nat.suc Nat.zero) (Nat.suc Nat.zero)\n"
    );
}

/// A bare name under which the tree has several constructors, for the type to decide (here an author wrote it): each of them is brought under it.
#[test]
fn a_bare_name_that_constructors_share_is_brought_for_each() {
    let a = "pub data A : Type 0 where\n  nil : A\n";
    let b = "pub data B : Type 0 where\n  nil : B\n";
    let mut c = Citing::over("nil", &[("lib.A", a), ("lib.B", b)], &[]);
    let (ta, tb) = (c.item("lib.A", "A"), c.item("lib.B", "B"));
    let mut scope = lent("lib.A", None, &["nil"]);
    scope.uses.extend(lent("lib.B", None, &["nil"]).uses);
    for (name, ty) in [("x", ta), ("y", tb)] {
        c.h.define((name, false), |h, g| {
            let body = (h.entry).term(&mut h.names, g, Span::new(0, 3), &scope);
            (g.global(ty, AT), body.expect("it reads"))
        });
    }
    let print = c.printed();
    assert!(
        print.contains("x = nil\n") && print.contains("y = nil\n"),
        "{print}"
    );
    // where the header states a line for one of them, the print has a line for the other
    let mut c = Citing::over("nil", &[("lib.A", a), ("lib.B", b)], &[]);
    c.headed(
        &[],
        &[UseLine {
            applied: Default::default(),
            path: "lib.A.nil".to_string(),
            rename: None,
            public: false,
            unfoldable: false,
            at: AT,
            form: None,
        }],
    );
    let (ta, tb) = (c.item("lib.A", "A"), c.item("lib.B", "B"));
    for (name, ty) in [("x", ta), ("y", tb)] {
        c.h.define((name, false), |h, g| {
            let body = (h.entry).term(&mut h.names, g, Span::new(0, 3), &scope);
            (g.global(ty, AT), body.expect("it reads"))
        });
    }
    let print = c.printed();
    assert!(print.contains("from lib.B use nil\n"), "{print}");
    assert!(
        print.contains("x = nil\n") && print.contains("y = nil\n"),
        "{print}"
    );
}

const ASK: &str = "from lib.Nat use ℕ, zero, suc\n\npub record Named : Type 0 where\n  pub ask : ℕ\n\nabbrev pub first : Named\nfirst = record { ask = suc zero }\n";

fn stated(path: &str) -> UseLine {
    UseLine {
        applied: Default::default(),
        path: path.to_string(),
        rename: None,
        public: false,
        unfoldable: false,
        at: AT,
        form: None,
    }
}

/// The print of a stated line that goes through a row reads back, also in a module that stands below the row's module. The stated line went by what the row shows. The print is read
/// back as a file, so by the walk, which there would ask for the file's own view of the row's module: but no loader stands behind that reading
/// ([`crate::scope::Scoper::with_no_loader`]). A first form of this wrote an internal error into the host's print.
#[test]
fn the_print_of_a_stated_line_through_a_row_reads_back_from_below_the_rows_module() {
    let files = [
        ("lib.D", "abbrev pub y : Type 1\ny = Type 0\n"),
        ("lib.X", "pub use lib.D as DD\n"),
    ];
    for (path, text) in [
        ("lib.X.DD.y", "from lib.X.DD use y\n"),
        ("lib.X.DD", "use lib.X.DD\n"),
    ] {
        let lines = [ImportLine {
            module: "lib.X".to_string(),
            at: AT,
        }];
        let files = files.map(|(name, text)| (name.to_string(), text.to_string()));
        let mut resolve = MemoryModules(files.into_iter().collect());
        let opts = CheckOptions::on(antt_terms::StackBudget::UNLIMITED);
        let mut entry = Entry::open("lib.D.K", &lines, &mut resolve, opts).expect("opens");
        entry.prints();
        let available: crate::scope::Available = (entry.imports().iter())
            .map(|(line, found)| (line.module.clone(), found.clone()))
            .collect();
        let loaded = std::sync::Arc::new(crate::scope::with_reasons_in_words(&available));
        let read = entry.headed(Vec::new(), &[stated(path)], &loaded);
        read.unwrap_or_else(|refused| panic!("{}", refused.message));
        let print = entry.printed();
        assert_eq!(print.text, text);
        assert_eq!(print.read_otherwise, Vec::new(), "{}", print.text);
        assert!(!print.incomplete, "{}", print.text);
    }
}

/// A line that does not say its form, and brought a module and an item, is printed as the two lines that a text needs. The module's line bears no
/// `unfoldable`: a module has no body to pass on.
#[test]
fn a_line_that_brought_a_module_and_an_item_is_printed_as_two() {
    let files = [
        ("lib.A", "unfoldable pub K : Type 1\nK = Type 0\n"),
        (
            "lib.Code",
            "abbrev pub routine : Type 1\nroutine = Type 0\n",
        ),
        (
            "lib.Lib",
            "unfoldable pub from lib.A use K\npub use lib.Code as K\n",
        ),
    ];
    for (unfoldable, lines) in [
        (false, "use lib.Lib.K\nfrom lib.Lib use K\n"),
        (true, "use lib.Lib.K\nunfoldable from lib.Lib use K\n"),
