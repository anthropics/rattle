























                        "asked whether the types of {a_name} and {b_name} are equal, the kernel answers {other}, though answers of yes join them: one of those answers is wrong"
                        counts.sampled_lost += 1;
                        println!("the types of {a_name} and {b_name}: past a limit");
                    "LevelScope" => counts.types_refused += 1,
                    "ResourceLimit" => {
                    "yes" => equal.push((a, b)),
                    "{}: with nothing assumed, it against what it seals gives {shut}, and two variables of its type give {any_two}; the two should agree",
                    &mut counts.shut_by_eta
                    &mut counts.shut_no
                    ),
                    // (the second type names a level parameter that the first definition has not)
                    a: all[a].ty,
                    b: all[b].ty,
                    continue;
                    counts.sampled_lost += 1;
                    other => panic!(
                    println!("{name}: {what}: past a limit");
                    s.name
                    shut == any_two && (shut == "yes" || shut == "no"),
                    }
                "no" => unequal.push((i, k)),
                "ResourceLimit" => {}
                "ResourceLimit" => {}
                "yes" => counts.elsewhere_yes += 1,
                "yes" => equal.push((i, k)),
                "{name}: the types are equal, and it is refused"
                "{}: under its face it should equal what it seals, and the answer is {other}",
                ("Prim.Derive.sym", "std.Path.sym"),
                ("Prim.Derive.sym", "std.Path.sym'.@unfolding"),
                );
                .as_ref()
                .ok()
                .unwrap_or_else(|| panic!("no definition {name}"))
                == Some(&here)
                _ => counts.elsewhere_refused += 1,
                _ => counts.types_refused += 1,
                a: ty,
                assert!(
                b: all[k].ty,
                behind,
                body: d.body.term()?,
                continue;
                counts.unfolds_lost += 1;
                face,
                id: DefId(u32::try_from(i).expect("few")),
                id: DefId(u32::try_from(i).expect("few")),
                if a == b || sampled.contains(&(a, b)) {
                if answer == "ResourceLimit" {
                if shut == "no" {
                let (a_name, b_name) = (&all[a].name, &all[b].name);
                let _region = ts.scratch();
                let any_two = ask("any two of its type", any_two);
                let levels: Vec<&str> = all[a].levels.iter().map(String::as_str).collect();
                let types = Statement::EqualTypes {
                levels: d.level_names.iter().map(|n| n.to_string()).collect(),
                levels: d.level_names.iter().map(|n| n.to_string()).collect(),
                match in_words(g.judge(&levels, types)).as_str() {
                name: d.name.to_string(),
                name: d.name.to_string(),
                panic!("{}: sealed, but its declared type is not a subtype", d.name)
                println!("{}: the constant and its body: {e}", d.name);
                println!("{}: {what}: past a limit", s.name);
                s.name
                tm: body,
                ty,
                ty: all[k].ty,
                ty: d.ty,
                types != "yes" || here == "yes" || here == "ResourceLimit",
                }
                }
                }
                }
                } else {
                };
            "CofibrationNotEntailed" => &mut counts.shut_refused,
            "equal types that are two terms: those of {} and {}",
            "ResourceLimit" => &mut counts.sealed_lost,
            "ResourceLimit" => &mut counts.sealed_lost,
            "the kernel says no of the types of {} and {}, though answers of yes join them: one of those answers is wrong",
            "the types of {} and {}",
            "yes" => &mut counts.opens_yes,
            "yes",
            "yes",
            "yes",
            "{}: a reference to it should have the type `A` of its declared `A [ψ ↦ u]`",
            "{}: its body at its type",
            && counts.elsewhere_refused >= expected.definitions
            && counts.elsewhere_yes >= expected.elsewhere_yes
            && counts.sealed >= expected.sealed
            && counts.shut_no >= expected.sealed / 4,
            && counts.types_no >= expected.definitions
            && counts.types_refused >= 1
            && counts.types_yes >= expected.types_yes
            && counts.types_yes_apart >= expected.types_yes_apart
            && counts.types_yes_implied >= expected.types_yes / 3
            && matches!(verdict, Verdict::Accepted | Verdict::AcceptedWithAxioms),
            (all.iter().position(|d| d.name == name))
            ),
            );
            // (one of the far two may be a near one, or the other far one. Asked twice, a body that fits there would be admitted
            // twice under one name, and the second session would refuse the name)
            ],
            _ => {
            a: all[a].ty,
            a: constant,
            a: f,
            a: of_two(1),
            a: under(f),
            all[a].name,
            all[a].name, all[b].name
            all[a].name, all[b].name
            all[b].name
            answer
            ask(Statement::Holds { ty, tm: body }),
            asked.push(k);
            assert!(
            assert_eq!(here, in_words(door.map(Some)), "{name}");
            b: all[b].ty,
            b: body,
            b: of_two(0),
            b: s.behind,
            b: under(s.behind),
            class[x] = class[class[x]];
            continue;
            d.name
            definitions: 2000,
            definitions: 3000,
            elsewhere_yes: 110,
            elsewhere_yes: 200,
            equal_types: &[
            equal_types: &[],
            Err(e) if e.kind == ErrorKind::ResourceLimit => {
            for &b in &class {
            for (what, answer) in [("the body there", &here), ("the two types", &types)] {
            i * 104_729 + 7,
            i * 7919 + 13,
            i + 1,
            i + 2,
            i + n - 1,
            i + n - 2,
            if answer == "ResourceLimit" {
            if k == i || asked.contains(&k) {
            in_words(g.judge(&levels, Statement::Holds { ty: s.ty, tm: f })),
            in_words(g.judge(&levels, types)),
            let answer = in_words(g.judge(&levels, question));
            let door = second.add_definition(&name, &levels, twins[k].ty, twin.body);
            let here = ask(Statement::Holds {
            let name = format!("{} at the type of {}", d.name, all[k].name);
            let Tm::SubTy(ty, face, behind) = g.terms().get(d.ty) else {
            let types = ask(Statement::EqualTypes {
            lost: 0,
            lost: 2,
            match here.as_str() {
            match types.as_str() {
            members.entry(c).or_default().push(x);
            Ok(Some(_)) => counts.unfolds_yes += 1,
            other => panic!(
            other => panic!("{}: the constant and its body: {}", d.name, in_words(other)),
            s.name
            Sealed {
            sealed: 1200,
            sealed: 2000,
            Some(Defined {
            std::fs::canonicalize(l.src().expect("a library of files"))
            ty,
            ty: s.ty,
            ty: ts.add(Tm::Pi(ts.name("ψ"), ts.add(Tm::PrfType(s.face)), s.ty)),
            ty: ts.add(Tm::Pi(x, s.ty, ts.add(Tm::Pi(y, s.ty, s.ty)))),
            types_yes: 200,
            types_yes: 90,
            types_yes_apart: 10,
            types_yes_apart: 20,
            x = class[x];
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
            });
            });
            };
        "lib/src",
        "port/cubical/src",
        "the library is not admitted in full"
        "{path}: fewer than expected: {counts:?}"
        "{path}: more than {} answers were lost to a limit: {counts:?}",
        );
        );
        );
        );
        );
        *(match ask("under its face, it and what it seals", opens).as_str() {
        *(match shut.as_str() {
        ..Counts::default()
        .collect()
        .collect();
        .collect();
        .defs()
        .enumerate()
        .expect("a library's source root");
        .filter(|&(a, b)| text(a) != text(b))
        .filter(|(_, d)| !d.name.ends_with(".@abbrev"))
        .filter(|(_, d)| !d.name.starts_with("Prim.Axiom.resize"))
        .filter(|(_, d)| d.body == DefBody::Sealed)
        .filter_map(|(i, d)| Some((i, d?)))
        .filter_map(|(i, d)| {
        .iter()
        .join("../..")
        .join(path)
        .map(|(i, d)| {
        .map(|k| k % n)
        .map(|k| ts.level(Level::param(LevelParam(u32::try_from(k).expect("few")), 0)))
        .position(|l| {
        // (so that the questions leave nothing in the arena)
        // the two definitions before it, the two after it, and two far from it
        ]
        assert_eq!(
        assert_eq!(
        assert_eq!(
        checked.unusable.is_empty()
        class[a] = b;
        counts.definitions >= expected.definitions
        counts.own_body += 1;
        counts.sealed += 1;
        counts.unfolds_lost + counts.sampled_lost + counts.sealed_lost <= expected.lost,
        definitions: all.len(),
        equal.push((a, b));
        Err(e) => format!("{:?}", e.kind),
        Expected {
        Expected {
        expected.lost
        for &a in &class {
        for (x, &c) in self.class.iter().enumerate() {
        for k in [
        if equal.contains(&(a, b)) {
        implied += usize::from(a == b);
        let (a, b) = (at(a), at(b));
        let (a, b) = (root(&mut class, a), root(&mut class, b));
        let (ty, body) = (d.ty, d.body);
        let (x, y) = (ts.name("x"), ts.name("y"));
        let _region = ts.scratch();
        let _region = ts.scratch();
        let _region = ts.scratch();
        let any_two = Statement::Equal {
        let ask = |s: Statement| in_words(g.judge(&levels, s));
        let ask = |what: &str, question: Statement| {
        let at = |name: &str| {
        let constant = reference(ts, d.id, levels.len());
        let f = reference(ts, s.id, levels.len());
        let levels: Vec<&str> = all[a].levels.iter().map(String::as_str).collect();
        let levels: Vec<&str> = d.levels.iter().map(String::as_str).collect();
        let levels: Vec<&str> = s.levels.iter().map(String::as_str).collect();
        let mut asked: Vec<usize> = Vec::new();
        let mut members: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
        let n = all.len();
        let of_two = |k| ts.add(Tm::Lam(x, ts.add(Tm::Lam(y, ts.add(Tm::Var(Ix(k)))))));
        let opens = Statement::Equal {
        let shut = ask("with nothing assumed, it and what it seals", shut);
        let shut = Statement::Equal {
        let types = Statement::EqualTypes {
        let under = |t| ts.add(Tm::LamP(s.face, t));
        let unfolds = Statement::Equal {
        let within = |&&(a, b): &&(usize, usize)| self.class[a] == self.class[b];
        match g.judge(&levels, unfolds) {
        members.into_values().filter(|m| m.len() > 1).collect()
        Ok(None) => "no".to_string(),
        Ok(Some(_)) => "yes".to_string(),
        panic!(
        println!(
        unequal.iter().find(within).copied()
        while class[x] != x {
        x
        {
        }
        }
        }
        }
        }
        }
        })
        })
        }) += 1;
        }) += 1;
        });
        },
        },
        };
        };
        };
        };
        };
        };
        };
    (counts.types_yes, counts.types_no) = (equal.len(), unequal.len());
    );
    );
    );
    );
    );
    // (told, so that a count which moves can be laid to its pairs)
    // `shut_no` is a quarter of the floor on `sealed`.
    // Each ordered pair inside a class that the sample did not answer yes to is asked directly, so that the ends of a chain are compared and
    // Near pairs are asked both ways, so the floor on `types_yes_implied`, a third of the floor on `types_yes`, is met by symmetry alone. A
    // not only its links.
    // sealed constant with an `unfolding` line seals a term that is typed only under its face, and cannot answer "no": so the floor on
    // the answers to `type ≡ another definition's type`, by the two definitions' places in `all`
    // The pairs that are asked by name, whatever the sample holds.
    /// `A` only under `ψ`
    /// `body : another definition's type`, as the second session's admitting call answers
    /// `body : type`, of each definition: a yes, as it was when the definition was admitted
    /// `f ≡ u : A` with no symbol assumed: a "no"; a yes where any two elements of `A` are equal; refused where `u` has the type
    /// `the constant ≡ body : type`, of each definition: a yes, unless the task runs past a limit, which the definition's own check stayed
    /// `type ≡ another definition's type`
    /// `type ≡ type`, asked of each ordered pair inside a class that the sample did not answer yes to: a yes, by the law
    /// `λ[ψ]. f ≡ λ[ψ]. u : [ψ] → A`, of each sealed constant `f : A [ψ ↦ u]`: a yes
    /// A floor for a weaker conversion: `types_yes` is mostly pairs of one term, which a conversion that only walks two copies equates. It
    /// a question on a body at another type, or on two types, where the task runs past a limit
    /// answers is then wrong: that "no", or a "yes" of the chain. (A conversion that is weaker alike in both orders can keep the law.)
    /// definitions there are, so one definition more or fewer moves which such pairs it meets.
    /// each position's class, named by one of its members
    /// fires on a large loss, not on one wrong pair.
    /// how many of the answers joined two positions that those before had joined already
    /// Judgmental equality is an equivalence relation. So no "no" lies between two types that a chain of "yes" joins, whichever
    /// kernel and the library and not on the machine. One more means that a comparison has become expensive, or that a new one is:
    /// look at it before raising this.
    /// Of `types_yes` and `types_yes_by_law`, those between two types that are not one term, so that conversion has more to do than
    /// Of `types_yes`, those that the ones before them imply by symmetry and transitivity. Most are one pair asked the other way
    /// Pairs of definitions whose types are equal and are two terms, asked by name and counted with the others. The far pairs of the sample go by how many
    /// round. A "no" in the place of one of these is a breach of the law ([`Joined::breach`]).
    /// steps; `Hopf.sect-sq.@unfolding` compared with its body runs past 50,000,000.)
    /// The classes of more than one member.
    /// The most answers that may run past a limit. It is set to the number seen: the limit met is the count of steps, which depends on the
    /// the question under the face or the one with nothing assumed, where the task runs past a limit
    /// walk two copies. (By antt-text's content hash.)
    /// way round each link was asked. Returns the first pair of `unequal`, the pairs that got a "no", that lies inside a class. One of the
    /// within: the comparison can cost far more than the check. (In the cubical port all of `Hopf.sect-sq`'s kernel tasks come to 4,568
    assert!(
    assert!(
    assert!(
    assert_eq!((three.implied, three.classes()), (1, vec![vec![0, 1, 2]]));
    assert_eq!(counts.own_body, counts.definitions);
    assert_eq!(joined(2, &[(0, 1)]).breach(&[(1, 0)]), Some((1, 0)));
    assert_eq!(names(&all), names(&twins), "the two sessions differ");
    assert_eq!(three.breach(&[(0, 3)]), None);
    assert_eq!(three.breach(&[(3, 0), (2, 0)]), Some((2, 0)));
    behind: TmId,
    body: TmId,
    checked.globals
    class: Vec<usize>,
    clippy::disallowed_fields,
    clippy::disallowed_methods,
    counts
    counts.types_yes_apart = apart.len();
    counts.types_yes_by_law = equal.len() - counts.types_yes;
    counts.types_yes_implied = by_yes.implied;
    definitions: usize,
    definitions: usize,
    elsewhere_refused: usize,
    elsewhere_yes: usize,
    elsewhere_yes: usize,
    equal_types: &'static [(&'static str, &'static str)],
    face: TmId,
    fn breach(&self, unequal: &Pairs) -> Option<(usize, usize)> {
    fn classes(&self) -> Vec<Vec<usize>> {
    fn root(class: &mut [usize], mut x: usize) -> usize {
    for &(a, b) in &apart {
    for &(a, b) in equal {
    for (a, b) in by_name {
    for (i, (d, twin)) in all.iter().zip(&twins).enumerate() {
    for class in by_yes.classes() {
    for s in sealed(g) {
    id: DefId,
    id: DefId,
    if let Some((a, b)) = by_yes.breach(&unequal) {
    implied: usize,
    Joined { class, implied }
    let (all, twins) = (defined(&g), defined(&second));
    let (g, mut second) = (session_of(src, stack), session_of(src, stack));
    let (mut equal, mut unequal) = (Vec::new(), Vec::new());
    let apart: Vec<(usize, usize)> = (equal.iter().copied())
    let by_name = expected.equal_types;
    let by_yes = joined(all.len(), &equal);
    let checked = check_library(&project, library, options).expect("checked");
    let class = (0..n).map(|x| root(&mut class, x)).collect();
    let counts = antt_terms::with_large_stack(move |stack| counted(&library(path), by_name, stack));
    let here = std::fs::canonicalize(src).expect("a directory");
    let library = (project.libraries.iter())
    let limits = Limits::on(stack);
    let mut class: Vec<usize> = (0..n).collect();
    let mut counts = Counts {
    let mut implied = 0;
    let names = |ds: &[Defined]| ds.iter().map(|d| d.name.clone()).collect::<Vec<_>>();
    let options = CheckOptions::under(limits);
    let own: Vec<_> = (0..levels)
    let project = Project::locate(src).expect("readable").expect("a project");
    let rows = g.defs().iter().enumerate();
    let sampled: BTreeSet<(usize, usize)> = equal.iter().copied().collect();
    let text = |x: usize| antt_text::digest::hash_term(ts, &g, all[x].ty);
    let three = joined(4, &[(0, 1), (2, 1), (1, 0)]);
    let ts = g.terms();
    let ts = g.terms();
    let verdict = Verdict::of_file(&[], None, &checked.modules);
    let with_body = g
    levels: Vec<String>,
    levels: Vec<String>,
    lost: usize,
    match answer {
    name: String,
    name: String,
    opens_yes: usize,
    own_body: usize,
    Path::new(env!("CARGO_MANIFEST_DIR"))
    println!("{path}: {counts:?}");
    reason = "a test reads what it likes"
    rows.filter_map(|(i, d)| Some((i, d?)))
    run(
    run(
    sampled_lost: usize,
    sealed: usize,
    sealed: usize,
    sealed_counted(&g, &mut counts);
    sealed_lost: usize,
    shut_by_eta: usize,
    shut_no: usize,
    shut_refused: usize,
    ts.add(Tm::Def(id, ts.level_args(&own)))
    ty: TmId,
    ty: TmId,
    types_no: usize,
    types_refused: usize,
    types_yes: usize,
    types_yes: usize,
    types_yes_apart: usize,
    types_yes_apart: usize,
    types_yes_by_law: usize,
    types_yes_implied: usize,
    unfolds_lost: usize,
    unfolds_yes: usize,
    with_body.collect()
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
#![allow(
#[derive(Default, Debug)]
#[ignore = "slow: run it by name when Globals::judge or what it calls changes"]
#[test]
#[test]
#[test]
)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `Globals::judge` on well-typed terms in number. The kernel's own tests of it ask
//! about a small cast and about random raw terms, nearly all of which are refused. Here a whole
//! known, or can be had from `Globals::add_definition` in a second session that holds the same library.
//! library is elaborated, and every definition that has a body gives questions whose answer is
//! sealed constant (`docs/kernel/sealed.md`) is compared with what it seals, with its face assumed and,
//! The answers on pairs of types are also held to a law: equality is an equivalence relation. And each
//! where that is well typed, with nothing assumed.
/// "yes", "no", or the kind of the refusal.
/// (An abbreviation's twin is left out: it is the abbreviation's own body over fewer parameters. The far pairs of the sample go by how
/// (The definition that holds the body of an abstract `x : S` has the
/// (The floors lie about a quarter under the counts. Which pairs are sampled goes by the order of the definitions, so the pairs
/// `equal`: the pairs that got a yes, as positions in a list of `n`.
/// A definition with a body: its number, level parameters, type and body.
/// A floor of 200 lies about a quarter under the counts of 275 and 255 yes answers; a re-ordering of the definitions
/// A reference to definition `id`, at its own level parameters, of which there are `levels`.
/// A sealed constant `f : A [ψ ↦ u]` (`docs/kernel/sealed.md`): its number, level parameters, and `A`, `ψ` and `u`.
/// asked of two variables: `λ x y. x ≡ λ x y. y : A → A → A`. It is a yes if `ψ` holds with nothing assumed, or if `A` looks at its
/// definitions share a type only if their ψ' agree.
/// elements only under `ψ`, as `[ψ] → B` does: no library here has either, so the assertion below does not allow them. Any other yes
/// here. So before moving a floor, find out why its count fell: the sample moved, the library's types did, or conversion finds less.
/// many definitions there are, so each new twin would move them all. `Prim.Axiom.resize`, which came after the floors were set, is left out for that reason alone.)
/// means that the seal leaks.
/// moved the counts by 6 to 7%. The two lost answers are `Hopf.sect-sq`'s.)
/// of `Prim.Derive.sym` with the two of `std.Path` are asked by name.)
/// Positions in a list of types, in classes: two positions share a class if a chain of yes answers joins them.
/// So with no symbol assumed `f ≡ u : A` is a "no", with three exceptions. It is a yes if any two elements of `A` are equal, which is
/// The counts are over a floor, so that the test cannot pass on nothing. The assertions in [`counted`] catch the kernel contradicting itself or
/// the law. Any other "no" that should be a "yes", given alike by `judge` and `add_definition`, passes them and shows only as a low count
/// The library with this source root, elaborated in one session of the kernel's.
/// type `[ψ'] → S`, ψ' being the guards of what x's `unfolding` line opens (docs/elaborator/s4-bidirectional-rules.md §4.14), so two such
/// What a library's counts are held to: five floors and a ceiling.
/// What is known of a sealed constant `f : A [ψ ↦ u]`: a reference to it has the type `A`; under `ψ` it is `u`; nothing else unfolds it.
fn counted(src: &Path, by_name: &[(&str, &str)], stack: StackBudget) -> Counts {
fn defined(g: &Globals) -> Vec<Defined> {
fn in_words<T>(answer: Result<Option<T>, Error>) -> String {
fn joined(n: usize, equal: &Pairs) -> Joined {
fn library(path: &str) -> PathBuf {
fn on_the_cubical_port() {
fn on_the_standard_library() {
fn reference(ts: &Terms, id: DefId, levels: usize) -> TmId {
fn run(path: &'static str, expected: Expected) {
fn sealed(g: &Globals) -> Vec<Sealed> {
fn sealed_counted(g: &Globals, counts: &mut Counts) {
fn session_of(src: &Path, stack: StackBudget) -> Globals {
fn the_law_sees_a_no_between_two_that_answers_of_yes_join() {
impl Joined {
struct Counts {
struct Defined {
struct Expected {
struct Joined {
struct Sealed {
type Pairs = [(usize, usize)];
use antt_elab::project::Project;
use antt_elab::session::{CheckOptions, Verdict, check_library};
use antt_terms::globals::{DefBody, Statement};
use antt_terms::level::{Level, LevelParam};
use antt_terms::store::Limits;
use antt_terms::syntax::{DefId, Ix, Terms, Tm, TmId};
use antt_terms::{Error, ErrorKind, Globals, StackBudget};
use std::collections::{BTreeMap, BTreeSet};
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
