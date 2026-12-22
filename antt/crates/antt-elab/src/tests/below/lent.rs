

























                    ..
                    dir: own,
                    threads: 0,
                    why: NotUsed::Stale { .. },
                "PREMISE: {name}"
                "{name}: {record:?}"
                "{} {:?} assumed {} on {:?} {errors:?} {helpers:?}",
                ..CheckOptions::on(stack)
                ..CheckOptions::on(stack)
                .collect();
                .map(|a| format!("{} : {} = {}", a.name, a.ty, a.body))
                allow_holes: flag,
                allow_holes: true,
                at: FaultAt::Install,
                built: Some(BuiltModule::default()),
                cache: own.map(|dir| Cache { dir, threads: 0 }),
                cache: Some(Cache {
                cache_below: below,
                cache_below: below,
                d.name, d.status, d.assumed, d.depends_on_holes
                d.run(&h(f, g), &u(2 * n + 1), !first);
                d.run(&h(f, g), &u(2 * n), first);
                declaration: "on-f".to_string(),
                false => g.universe(Level::num(0), at),
                identity: String::new(),
                keeps_its_imports: false,
                matches!(record, RecordUse::NotFound { .. }),
                RecordUse::NotInstalled {
                row(&c, "r").record,
                row(&plain, name).status,
                Status::Admitted,
                syntax: Vec::new(),
                true => g.hole(None, None, at),
                }
                }),
            "-- below\n".repeat(n)
            "from H use N, z\n\nabbrev pub {first} : N\n{first} = z\n\nabbrev pub {second} : N\n{second} = z\n\npub r : Id N p q\nr = refl\n\npub t : N\nt = z\n"
            "from H use S\n\npub ruleset T = (S)\n{}",
            "Gen.M" => Ok(PluginModule {
            "{:?}",
            "{:?}",
            "{:?}",
            "{name}: {record:?}"
            (true, true) => (self.of_the_flag(), vec![all_of(self.plain())]),
            )
            ),
            );
            );
            ..o
            _ => (self.plain(), Vec::new()),
            _ => Err(format!("there is no module {name}")),
            _ => None,
            allow_holes: flag,
            assert!(
            assert!(!installed(&c, name), "{name}");
            assert!(!installed(&c, name), "{name}");
            assert!(holds(&self.plain()) == before, "something below has moved");
            assert!(installed(&c, name), "{name}: {:?}", row(&c, name).record);
            assert!(installed(&c, name), "{name}: {:?}", row(&c, name).record);
            assert_eq!(
            assert_eq!(rows(&c), rows(&fresh), "two folders: {}", self.two);
            assert_ne!(row(&c, name).status, Status::Admitted, "{name}");
            check_modules(&["Top".to_string()], &mut resolve, opts).expect("the session opens")
            drop(with_planted_fault(fault, check));
            for (n, (f, g)) in bodies.iter().enumerate() {
            format!(
            g.clause(Lhs::Alias, body, Vec::new(), at);
            installed(&c, "a") && installed(&c, "by-g"),
            let body = match hole {
            let check = || check_modules(&["U".to_string()], &mut MemoryModules(texts), opts);
            let errors: Vec<String> = d.errors.iter().map(|e| e.message.to_string()).collect();
            let fault = Fault {
            let helpers: Vec<String> = (d.auxiliary.iter())
            let mut g = m.builder().group(&[], &[]);
            let mut resolve = WithPlugins::new(texts, plugins).expect("each root is a library");
            let name = names.given(&crate::tests::nm("x"), "this test", at)?;
            let opts = CheckOptions {
            let opts = CheckOptions {
            let plugins = Plugins::new(vec![Arc::new(Twice) as Arc<dyn Plugin>]).expect("one");
            let record = &row(&c, name).record;
            let texts = [("Top".to_string(), "from Gen.M use x\n".to_string())];
            let texts = Box::new(MemoryModules(texts.into_iter().collect()));
            let ty = g.universe(Level::num(1), at);
            m.submit(&names, &g.function(name, ty)?);
            matches!(
            matches!(row(&c, "on-f").record, RecordUse::NotFound { .. }),
            matches!(why, Some(NotUsed::Stale { .. })),
            RecordUse::NotInstalled { why, .. } => Some(why),
            room: Room::new(&format!("lent-{test}-{two}")),
            row(&c, "on-f").record
            row(&c, "r").record
            rows(&c)
            std::fs::remove_dir_all(d.plain().join("records")).expect("removed");
            two,
            }
            }),
            };
            };
            };
            };
        "a plug-in that declares a name twice".into()
        "Gen"
        "pub data N : Type 0 where\n  z : N\n  s : N → N\n\npub f : N\nf = {f}\n\nabbrev pub g : N\ng = {g}\n"
        "{record:?}"
        "{record:?}"
        &self,
        ("?", "?"),
        ("?", "s z"),
        ("?", "s z"),
        ("N", "s z"),
        ("z", "?"),
        ("z", "s z"),
        ("z", "s z"),
        ("z", "s z"),
        ("z", "z"),
        (d.status, errors)
        )
        )
        );
        );
        );
        );
        .collect()
        .collect();
        .into_iter()
        .map(|(name, text)| (name.to_string(), text))
        .map(|d| {
        // (in its signature too, so that nothing stands in for it)
        [false, true].map(|two| Dirs {
        _: &str,
        a_hole_that_is_dug_beneath_a_lent_record_is_told_or_unseats_it,
        a_run_under_the_flag_installs_what_a_run_without_it_recorded,
        an_empty_pack_of_the_flags_own_hides_the_pack_below,
        antt_terms::with_large_stack(move |stack| {
        antt_terms::with_large_stack(move |stack| {
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(!loaded(of(&c, "U")), "PREMISE: U is made from source");
        assert!(installed(&c, "a") && installed(&c, "on-f"));
        assert!(installed(&c, "a") && installed(&c, "on-g") && installed(&c, "by-g"));
        assert!(installed(&c, "a"), "{:?}", row(&c, "a").record);
        assert!(installed(&c, "free"), "{:?}", row(&c, "free").record);
        assert!(installed(&c, "no"), "{:?}", row(&c, "no").record);
        assert!(installed(&c, "on-g"), "{:?}", row(&c, "on-g").record);
        assert!(made >= 4, "PREMISE: {made} records");
        assert!(row(&c, "a").depends_on_holes.is_empty());
        assert_eq!(d.records_of_u(d.of_the_flag()), made, "two: {}", d.two);
        assert_eq!(installed(&c, "a") && installed(&c, "on-f"), !d.two);
        assert_eq!(record.word(), "declined", "{record:?}");
        assert_eq!(record.word(), "stale-name-taken", "{record:?}");
        assert_eq!(row(&c, "dropped").status, Status::Admitted);
        assert_eq!(row(&c, "on-f").depends_on_holes, ["H.f"]);
        assert_eq!(row(&c, "on-f").depends_on_holes, ["H.f"]);
        assert_eq!(row(&c, "on-g").depends_on_holes, ["H.g"]);
        assert_eq!(second(&c), second(&run(None, Vec::new(), true)));
        assert_eq!(second(&c).0, Status::Rejected);
        assert_eq!(second(&plain).0, Status::Admitted, "PREMISE");
        assert_eq!(verdicts(&c), verdicts(&fresh), "two folders: {}", self.two);
        assert_ne!(row(&c, "by-g").status, Status::Admitted);
        assert_ne!(row(&c, "on-f").status, Status::Admitted);
        assert_ne!(row(&plain, "dropped").status, Status::Admitted, "PREMISE");
        assert_ne!(row(&plain, "on-f").status, Status::Admitted, "PREMISE");
        c
        crate::records::Pack::read(&at, "U", "").0.len()
        d.run(&h("?", "s z"), &u(0), true);
        d.run(&h("z", "s z"), &u(0), false);
        d.run(&h("z", "s z"), &u(0), false);
        d.run(&h("z", "s z"), &u(0), false);
        d.run(&holed, &text(0), true);
        d.run(&proved, &text("p", "q"), false);
        d.run(&proved, &text(0), false);
        d.run(&proved, &text(1), true);
        d.run(&proved, &u(0), false);
        dir: d.of_the_flag(),
        Err(Refusal::new(at.whole, "it has no syntax"))
        Err(Refusal::new(at.whole, "it has no syntax"))
        for d in Dirs::both(&format!("turns-{first}")) {
        for hole in [true, false] {
        for name in ["a", "on-f", "on-g", "by-g"] {
        for name in ["a", "on-f", "on-g", "by-g"] {
        for name in ["on-g", "above", "mine", "dropped"] {
        for name in ["on-g", "above", "mine", "dropped"] {
        for name in ["y", "dropped"] {
        for name in ["y", "t", "free"] {
        format!(
        format!(
        format!("{}\npub no : Id N z (s z)\nno = search\n", u(0)) + &"-- below\n".repeat(n)
        if !loaded(of(&c, "U")) {
        if d.two {
        if flag && self.two {
        let (own, below) = match (flag, self.two) {
        let at = Cache { dir, threads: 0 }.records_path_of("U");
        let at = Span::at(0);
        let before = holds(&self.plain());
        let below = (d.two.then(|| all_of(d.plain()))).into_iter().collect();
        let c = check_under(&texts, Some(own), below, under);
        let c = d.run(&h("?", "s z"), &u(1), true);
        let c = d.run(&h("N", "s z").replace("f : N", "f : N N"), &u(0), true);
        let c = d.run(&h("z", "?"), &u(1), true);
        let c = d.run(&h("z", "s z"), &text(2), false);
        let c = d.run(&holed, &text(1), false);
        let c = d.run(&holed, &u(1), true);
        let c = d.run(&proved, &text("q", "p"), true);
        let c = d.run(&proved, &text(2), false);
        let c = d.run(&proved, &u(1), true);
        let c = d.run(&proved, &u(2), true);
        let c = d.run(&proved, TEXT, true);
        let c = run(Some(d.of_the_flag()), below, true);
        let d = &of(c, "Gen.M").decls[1];
        let errors: Vec<String> = d.errors.iter().map(|e| e.message.to_string()).collect();
        let fresh = check_under(&texts, None, Vec::new(), under);
        let holed = h("?", "s z");
        let holed = h("z", "?");
        let made = d.records_of_u(d.plain());
        let plain = d.run(&holed, &u(0), false);
        let plain = d.run(&proved, TEXT, false);
        let plain = run(Some(d.plain()), Vec::new(), false);
        let proved = h("z", "s z");
        let proved = h("z", "s z");
        let proved = h("z", "s z");
        let proved = h("z", "s z");
        let record = &of(&c, "Gen.M").decls[1].record;
        let record = &row(&c, "t").record;
        let record = &row(c, name).record;
        let texts = [("H", h), ("U", u)];
        let under = move |o: CheckOptions| CheckOptions {
        let verdicts = |c: &LibraryChecked| crate::session::verdicts_among(&c.modules);
        let why = match record {
        match name {
        matches!(record, RecordUse::NotFound { given: 0 }),
        matches!(record, RecordUse::NotFound { given: 0 }),
        mut m: Filling<'_, 't>,
        mut names: crate::names::NameTable<'_, 't>,
        Ok(())
        self.room.dir("plain")
        self.room.dir(if self.two { "holes" } else { "plain" })
        Some(crate::session::Child::among(["Gen.M"], name))
        stale(&c, "by-g");
        stale(&c, "on-f");
        std::fs::create_dir_all(self.plain()).expect("made");
        threads: 0,
        Vec::new()
        |f: &str| h(f, "z") + "\npub data Q : N → Type 0 where\n  q : Q f\n\npub ruleset S = (q)\n";
        |n: usize| format!("{}{own}", u(n)).replace("pub by-g : Id N g (s z)\nby-g = refl\n", "");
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
        })
        })
        };
        };
        };
    (crate::records::Pack::empty("U", "").save(&own.records_path_of("U"))).expect("written");
    (of(c, "U").decls.iter())
    (of(c, "U").decls.iter().find(|d| d.name == name)).unwrap_or_else(|| panic!("no row of {name}"))
    )
    ) -> Result<(), Refusal> {
    );
    );
    /// One run over `H` and `U`, held to a run with no cache; and, under the flag in two folders, to leaving the folder below as it lay.
    ]);
    ];
    assert!(
    assert!(
    assert!(!installed(&d.run(&with_a_set("z"), &text(1), false), "T"));
    assert!(ended.is_err(), "the panic ends the run");
    assert!(holds(&d.plain()) == before, "something below has moved");
    assert!(opened.contains(&PathBuf::from("records/U.decls.oantt")));
    assert_eq!(d.records_of_u(d.of_the_flag()), made - 1);
    Bracket, BuiltModule, Filling, NamedTactic, Plugin, PluginModule, Plugins, Refusal, Scope,
    const TEXT: &str = "pub H : Type 0\nH = ?\n
    d.run(&proved, &format!("{U}\npub gone : N\ngone = z\n"), false);
    d.run(&proved, &u(0), false);
    d.run(&proved, &u(0), false);
    d.run(&proved, U, true);
    d.run(&with_a_set("?"), &text(0), true);
    fn both(test: &str) -> [Dirs; 2] {
    fn build(&self, at: &Bracket<'_>, _: &mut Scope<'_, '_, '_>) -> Result<Node, Refusal> {
    fn children(&self, name: &str) -> Option<Vec<crate::session::Child>> {
    fn describe(&self) -> String {
    fn fill<'t>(
    fn format(&self, at: &Bracket<'_>, _: &mut FmtScope<'_>) -> Result<String, Refusal> {
    fn module(&self, name: &str) -> Result<PluginModule, String> {
    fn of_the_flag(&self) -> PathBuf {
    fn plain(&self) -> PathBuf {
    fn records_of_u(&self, dir: PathBuf) -> usize {
    fn root(&self) -> &str {
    fn run(&self, h: &str, u: &str, flag: bool) -> LibraryChecked {
    fn tactics(&self, _: &str) -> Vec<NamedTactic> {
    for d in Dirs::both("back") {
    for d in Dirs::both("dug-abstract") {
    for d in Dirs::both("dug-unfolds") {
    for d in Dirs::both("never") {
    for d in Dirs::both("order-read") {
    for d in Dirs::both("refused") {
    for d in Dirs::both("stands") {
    for d in Dirs::both("taken") {
    for d in Dirs::both("twice") {
    for d in Dirs::both("while") {
    for first in [false, true] {
    format!(
    format!("{U}{}", "-- a comment\n".repeat(n))
    let (own, below) = (d.of_the_flag(), vec![all_of(d.plain())]);
    let [_, d] = Dirs::both("hidden");
    let [_, d] = Dirs::both("panic");
    let [_, d] = Dirs::both("unused");
    let [d, _] = Dirs::both("set");
    let before = holds(&d.plain());
    let bodies = [
    let c = d.run(&proved, &u(1), true);
    let c = d.run(&proved, &u(1), true);
    let ended = std::panic::catch_unwind(std::panic::AssertUnwindSafe(move || {
    let made = d.records_of_u(d.plain());
    let opened = archive::over_archives(&[
    let own = "\npub above : N\nabove = on-g\n\npub mine : N\nmine = ?\n\nabbrev K : Type 0 → N → Type 0\nK X y = X\n\npub dropped : N → N\ndropped = λ (x : K N g). x\n";
    let own = Cache {
    let proved = h("z", "s z");
    let proved = h("z", "s z");
    let proved = h("z", "s z");
    let record = &row(&c, "a").record;
    let record = &row(&c, "on-f").record;
    let run = |own: Option<PathBuf>, below: Vec<Below>, flag: bool| {
    let second = |c: &LibraryChecked| {
    let stale = |c: &LibraryChecked, name: &str| {
    let text =
    let text = |first: &str, second: &str| {
    let text = |n: usize| {
    let text = |n: usize| {
    let texts: Map<String, String> = [("H", proved.clone()), ("U", u(1))]
    let with_a_set =
    matches!(row(c, name).record, RecordUse::Installed { .. })
    room: Room,
    two: bool,
    use crate::session::{Fault, FaultAt, with_planted_fault};
    WithPlugins,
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
    }
    }
    }
    }
    }
    }));
    };
    };
    };
    };
    };
    };
    };
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A RUN UNDER `--allow-holes` MAY INSTALL A RECORD THAT A RUN WITHOUT THE FLAG MADE: from the module's own pack, or from its pack in a directory below, which is read
//! and never written. The record is held to its reads like any other. What no hole has touched is recorded for runs of both kinds. Each run here is held to a run under the same option with no cache, row by row.
/// [`U`] with `n` comments at its end: another text, so that its checked file is passed over and its groups are looked up one by one.
/// `a` reads nothing of `f` or `g`; `on-f` and `on-g` mention them and unfold nothing; `by-g` reads the body of `g`.
/// `dropped` mentions the hole where elaboration drops the mention: it was skipped, and has no record. `t`'s note prints a name behind the word `H`, which the hole has for its name: it read
/// `f` is abstract, so what mentions it reads its signature alone; `g` unfolds.
/// A FRONT END DECLARES THE HOLE'S NAME AGAIN, FILLED. Without the flag the hole is not admitted, so the second declaration is, and gets a record. Under the flag the name is taken by
/// A HOLE DUG BENEATH A RECORD IS NOT HIDDEN BY IT. A hole in a definition that unfolds leaves its row as it was. What only mentions it is installed, and is told to rest on the hole: that
/// A lent record is held to the order that it read.
/// A pack below lends only where the cache's own directory has no usable pack of the module: an empty one hides it, which is what a run leaves that has panicked over a lent record.
/// A plug-in whose module declares `x` twice: with a hole for its body, and then filled.
/// A RECORD THAT A RUN WITHOUT THE FLAG MADE NEVER RESTED ON A HOLE: in such a run what mentions a hole is skipped, and gets no record. So under the flag there is none to install for it.
/// A RECORD THAT WAS MADE WHILE THE HOLE STOOD comes from a run in which the holed definition, and all that mentions it, was not admitted. A group with no hole can fare otherwise
/// A run that panics while it installs a lent record leaves the folder below as it lay, and an empty pack at the module's own place: the next run elaborates the module's groups.
/// below; in one directory nothing is copied, and the pack does not grow.
/// is dropped too, or rests on one, does not, also once the hole is filled.
/// is settled from the kernel's items, and is no part of a record. What read its body has a read that fails, and is elaborated. A hole in an abstract definition moves its row, since the
/// kernel holds another kind of item for it: what mentions it is elaborated, and is told likewise.
/// Nor does a set of a set whose member is a constructor that rests on a hole.
/// Runs of both kinds by turns, while a hole is dug, filled and dug again, in each of the two definitions: each says what a run with no cache says ([`Dirs::run`]).
/// that no definition had that name. `free` looks at none of it, and is installed.
/// The first run under the flag installs what a run without it recorded. What a pack below has lent and the run has used is the flag's own from then on, so the run after needs nothing
/// the hole: that record is found and declined, and the declaration is refused, as in a run with no cache.
/// THE OTHER WAY: what a run under the flag records of a group that no hole has touched serves a run without the flag over the same directory. What mentions a hole, by a mention that
/// THE STATE THAT THIS WAS BUILT FOR: the hole is filled by a term that is refused, so what stands above it is made from source under the flag for the first time.
/// there than under the flag. Each such record is missed by its key or refused by a read. `y` spells a constructor that `D`, which rests on the hole, has too: its key differs.
/// What a pack below has lent and the run has not used is not saved.
/// What a run says of each declaration of `U`.
/// What does not wait for the refusal is installed.
/// What stands by its signature stays under the flag's key: the refusal that a run without the flag has kept of it is still there for the next such run.
/// Where the runs under the flag keep what they check: in the directory of the others, or in one of their own with that one below it.
abbrev pub K : Type 0 → Type 0 → Type 0\nK X Y = X\n
const U: &str = "from H use N, z, s, f, g\n\npub a : N\na = s z\n\npub on-f : N\non-f = f\n\npub on-g : N\non-g = g\n\npub by-g : Id N g (s z)\nby-g = refl\n";
fn a_hole_that_is_dug_beneath_a_lent_record_is_told_or_unseats_it() {
fn a_lent_record_is_held_to_the_order_that_it_read() {
fn a_lent_record_that_was_not_used_is_not_saved() {
fn a_panic_over_a_lent_record_leaves_an_empty_pack_of_the_flags_own() {
fn a_record_that_was_made_while_the_hole_stood_is_missed_or_refused_where_the_flag_matters() {
fn a_refused_body_that_stands_leaves_the_plain_refusal_in_its_place() {
fn a_run_under_the_flag_installs_what_a_run_without_it_recorded() {
fn a_run_without_the_flag_installs_what_a_run_under_it_recorded_beside_it() {
fn a_run_without_the_flag_records_nothing_that_rests_on_a_hole() {
fn a_set_that_reaches_a_hole_through_a_constructor_stays_under_the_flags_key() {
fn above_a_hole_that_is_filled_by_a_refused_term_the_rest_is_installed() {
fn an_empty_pack_of_the_flags_own_hides_the_pack_below() {
fn h(f: &str, g: &str) -> String {
fn installed(c: &LibraryChecked, name: &str) -> bool {
fn records_are_installed_from_an_archive_as_from_a_directory() {
fn row<'c>(c: &'c LibraryChecked, name: &str) -> &'c crate::session::DeclReport {
fn rows(c: &LibraryChecked) -> Vec<String> {
fn runs_of_both_kinds_by_turns_say_what_runs_with_no_cache_say() {
fn the_record_of_a_declaration_that_has_the_name_of_the_hole_is_declined() {
fn u(n: usize) -> String {
impl Dirs {
impl Plugin for Twice {
pub data D : Type 0 where\n  c : H → D\n
pub data E : Type 0 where\n  c : E\n
pub dropped : E → E\ndropped = λ (x : K E H). x\n
pub free : Type 1\nfree = Type 0\n";
pub t : package.H.N\nt = search (package.H.g)\n
pub y : E\ny = c\n
struct Dirs {
struct Twice;
use crate::build::{Level, Lhs, Node};
use crate::fmt::FmtScope;
use crate::plugin::{
use crate::session::{NotUsed, RecordUse};
use crate::span::Span;
use std::sync::Arc;
use super::*;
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
}
}
}
}
};
