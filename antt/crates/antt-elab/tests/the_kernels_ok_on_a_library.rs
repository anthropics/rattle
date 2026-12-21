// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `Globals::judge` on well-typed terms in number. The kernel's own tests of it ask
//! about a small cast and about random raw terms, nearly all of which are refused. Here a whole
//! library is elaborated, and every definition that has a body gives questions whose answer is
//! known, or can be had from `Globals::add_definition` in a second session that holds the same library.
//! The answers on pairs of types are also held to a law: equality is an equivalence relation. And each
//! sealed constant (`docs/kernel/sealed.md`) is compared with what it seals, with its face assumed and,
//! where that is well typed, with nothing assumed.

#![allow(
    clippy::disallowed_methods,
    clippy::disallowed_fields,
    reason = "a test reads what it likes"
)]

use antt_elab::project::Project;
use antt_elab::session::{CheckOptions, Verdict, check_library};
use antt_terms::globals::{DefBody, Statement};
use antt_terms::level::{Level, LevelParam};
use antt_terms::store::Limits;
use antt_terms::syntax::{DefId, Ix, Terms, Tm, TmId};
use antt_terms::{Error, ErrorKind, Globals, StackBudget};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

/// The library with this source root, elaborated in one session of the kernel's.
fn session_of(src: &Path, stack: StackBudget) -> Globals {
    let project = Project::locate(src).expect("readable").expect("a project");
    let here = std::fs::canonicalize(src).expect("a directory");
    let library = (project.libraries.iter())
        .position(|l| {
            std::fs::canonicalize(l.src().expect("a library of files"))
                .ok()
                .as_ref()
                == Some(&here)
        })
        .expect("a library's source root");
    let limits = Limits::on(stack);
    let options = CheckOptions::under(limits);
    let checked = check_library(&project, library, options).expect("checked");
    let verdict = Verdict::of_file(&[], None, &checked.modules);
    assert!(
        checked.unusable.is_empty()
            && matches!(verdict, Verdict::Accepted | Verdict::AcceptedWithAxioms),
        "the library is not admitted in full"
    );
    checked.globals
}

/// "yes", "no", or the kind of the refusal.
fn in_words<T>(answer: Result<Option<T>, Error>) -> String {
    match answer {
        Ok(Some(_)) => "yes".to_string(),
        Ok(None) => "no".to_string(),
        Err(e) => format!("{:?}", e.kind),
    }
}

/// A definition with a body: its number, level parameters, type and body.
struct Defined {
    id: DefId,
    name: String,
    levels: Vec<String>,
    ty: TmId,
    body: TmId,
}

/// (An abbreviation's twin is left out: it is the abbreviation's own body over fewer parameters. The far pairs of the sample go by how
/// many definitions there are, so each new twin would move them all. `Prim.Axiom.resize`, which came after the floors were set, is left out for that reason alone.)
fn defined(g: &Globals) -> Vec<Defined> {
    let with_body = g
        .defs()
        .iter()
        .enumerate()
        .filter_map(|(i, d)| Some((i, d?)))
        .filter(|(_, d)| !d.name.ends_with(".@abbrev"))
        .filter(|(_, d)| !d.name.starts_with("Prim.Axiom.resize"))
        .filter_map(|(i, d)| {
            Some(Defined {
                id: DefId(u32::try_from(i).expect("few")),
                name: d.name.to_string(),
                levels: d.level_names.iter().map(|n| n.to_string()).collect(),
                ty: d.ty,
                body: d.body.term()?,
            })
        });
    with_body.collect()
}

/// A sealed constant `f : A [ψ ↦ u]` (`docs/kernel/sealed.md`): its number, level parameters, and `A`, `ψ` and `u`.
struct Sealed {
    id: DefId,
    name: String,
    levels: Vec<String>,
    ty: TmId,
    face: TmId,
    behind: TmId,
}

fn sealed(g: &Globals) -> Vec<Sealed> {
    let rows = g.defs().iter().enumerate();
    rows.filter_map(|(i, d)| Some((i, d?)))
        .filter(|(_, d)| d.body == DefBody::Sealed)
        .map(|(i, d)| {
            let Tm::SubTy(ty, face, behind) = g.terms().get(d.ty) else {
                panic!("{}: sealed, but its declared type is not a subtype", d.name)
            };
            Sealed {
                id: DefId(u32::try_from(i).expect("few")),
                name: d.name.to_string(),
                levels: d.level_names.iter().map(|n| n.to_string()).collect(),
                ty,
                face,
                behind,
            }
        })
        .collect()
}

/// A reference to definition `id`, at its own level parameters, of which there are `levels`.
fn reference(ts: &Terms, id: DefId, levels: usize) -> TmId {
    let own: Vec<_> = (0..levels)
        .map(|k| ts.level(Level::param(LevelParam(u32::try_from(k).expect("few")), 0)))
        .collect();
    ts.add(Tm::Def(id, ts.level_args(&own)))
}

#[derive(Default, Debug)]
struct Counts {
    definitions: usize,
    /// `body : type`, of each definition: a yes, as it was when the definition was admitted
    own_body: usize,
    /// `the constant ≡ body : type`, of each definition: a yes, unless the task runs past a limit, which the definition's own check stayed
    /// within: the comparison can cost far more than the check. (In the cubical port all of `Hopf.sect-sq`'s kernel tasks come to 4,568
    /// steps; `Hopf.sect-sq.@unfolding` compared with its body runs past 50,000,000.)
    unfolds_yes: usize,
    unfolds_lost: usize,
    /// `body : another definition's type`, as the second session's admitting call answers
    elsewhere_yes: usize,
    elsewhere_refused: usize,
    /// `type ≡ another definition's type`
    types_yes: usize,
    types_no: usize,
    types_refused: usize,
    /// Of `types_yes`, those that the ones before them imply by symmetry and transitivity. Most are one pair asked the other way
    /// round. A "no" in the place of one of these is a breach of the law ([`Joined::breach`]).
    types_yes_implied: usize,
    /// `type ≡ type`, asked of each ordered pair inside a class that the sample did not answer yes to: a yes, by the law
    types_yes_by_law: usize,
    /// Of `types_yes` and `types_yes_by_law`, those between two types that are not one term, so that conversion has more to do than
    /// walk two copies. (By antt-text's content hash.)
    types_yes_apart: usize,
    /// a question on a body at another type, or on two types, where the task runs past a limit
    sampled_lost: usize,
    sealed: usize,
    /// `λ[ψ]. f ≡ λ[ψ]. u : [ψ] → A`, of each sealed constant `f : A [ψ ↦ u]`: a yes
    opens_yes: usize,
    /// `f ≡ u : A` with no symbol assumed: a "no"; a yes where any two elements of `A` are equal; refused where `u` has the type
    /// `A` only under `ψ`
    shut_no: usize,
    shut_by_eta: usize,
    shut_refused: usize,
    /// the question under the face or the one with nothing assumed, where the task runs past a limit
    sealed_lost: usize,
}

type Pairs = [(usize, usize)];

/// Positions in a list of types, in classes: two positions share a class if a chain of yes answers joins them.
struct Joined {
    /// each position's class, named by one of its members
    class: Vec<usize>,
    /// how many of the answers joined two positions that those before had joined already
    implied: usize,
}

/// `equal`: the pairs that got a yes, as positions in a list of `n`.
fn joined(n: usize, equal: &Pairs) -> Joined {
    fn root(class: &mut [usize], mut x: usize) -> usize {
        while class[x] != x {
            class[x] = class[class[x]];
            x = class[x];
        }
        x
    }
    let mut class: Vec<usize> = (0..n).collect();
    let mut implied = 0;
    for &(a, b) in equal {
        let (a, b) = (root(&mut class, a), root(&mut class, b));
        implied += usize::from(a == b);
        class[a] = b;
    }
    let class = (0..n).map(|x| root(&mut class, x)).collect();
    Joined { class, implied }
}

impl Joined {
    /// Judgmental equality is an equivalence relation. So no "no" lies between two types that a chain of "yes" joins, whichever
    /// way round each link was asked. Returns the first pair of `unequal`, the pairs that got a "no", that lies inside a class. One of the
    /// answers is then wrong: that "no", or a "yes" of the chain. (A conversion that is weaker alike in both orders can keep the law.)
    fn breach(&self, unequal: &Pairs) -> Option<(usize, usize)> {
        let within = |&&(a, b): &&(usize, usize)| self.class[a] == self.class[b];
        unequal.iter().find(within).copied()
    }

    /// The classes of more than one member.
    fn classes(&self) -> Vec<Vec<usize>> {
        let mut members: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
        for (x, &c) in self.class.iter().enumerate() {
            members.entry(c).or_default().push(x);
        }
        members.into_values().filter(|m| m.len() > 1).collect()
    }
}

#[test]
fn the_law_sees_a_no_between_two_that_answers_of_yes_join() {
    let three = joined(4, &[(0, 1), (2, 1), (1, 0)]);
    assert_eq!((three.implied, three.classes()), (1, vec![vec![0, 1, 2]]));
    assert_eq!(three.breach(&[(0, 3)]), None);
    assert_eq!(three.breach(&[(3, 0), (2, 0)]), Some((2, 0)));
    assert_eq!(joined(2, &[(0, 1)]).breach(&[(1, 0)]), Some((1, 0)));
}

/// What is known of a sealed constant `f : A [ψ ↦ u]`: a reference to it has the type `A`; under `ψ` it is `u`; nothing else unfolds it.
/// So with no symbol assumed `f ≡ u : A` is a "no", with three exceptions. It is a yes if any two elements of `A` are equal, which is
/// asked of two variables: `λ x y. x ≡ λ x y. y : A → A → A`. It is a yes if `ψ` holds with nothing assumed, or if `A` looks at its
/// elements only under `ψ`, as `[ψ] → B` does: no library here has either, so the assertion below does not allow them. Any other yes
/// means that the seal leaks.
fn sealed_counted(g: &Globals, counts: &mut Counts) {
    let ts = g.terms();
    for s in sealed(g) {
        let levels: Vec<&str> = s.levels.iter().map(String::as_str).collect();
        let f = reference(ts, s.id, levels.len());
        let under = |t| ts.add(Tm::LamP(s.face, t));
        let opens = Statement::Equal {
            ty: ts.add(Tm::Pi(ts.name("ψ"), ts.add(Tm::PrfType(s.face)), s.ty)),
            a: under(f),
            b: under(s.behind),
        };
        let shut = Statement::Equal {
            ty: s.ty,
            a: f,
            b: s.behind,
        };
        let (x, y) = (ts.name("x"), ts.name("y"));
        let of_two = |k| ts.add(Tm::Lam(x, ts.add(Tm::Lam(y, ts.add(Tm::Var(Ix(k)))))));
        let any_two = Statement::Equal {
            ty: ts.add(Tm::Pi(x, s.ty, ts.add(Tm::Pi(y, s.ty, s.ty)))),
            a: of_two(1),
            b: of_two(0),
        };
        let _region = ts.scratch();
        counts.sealed += 1;
        assert_eq!(
            in_words(g.judge(&levels, Statement::Holds { ty: s.ty, tm: f })),
            "yes",
            "{}: a reference to it should have the type `A` of its declared `A [ψ ↦ u]`",
            s.name
        );
        let ask = |what: &str, question: Statement| {
            let answer = in_words(g.judge(&levels, question));
            if answer == "ResourceLimit" {
                println!("{}: {what}: past a limit", s.name);
            }
            answer
        };
        *(match ask("under its face, it and what it seals", opens).as_str() {
            "yes" => &mut counts.opens_yes,
            "ResourceLimit" => &mut counts.sealed_lost,
            other => panic!(
                "{}: under its face it should equal what it seals, and the answer is {other}",
                s.name
            ),
        }) += 1;
        let shut = ask("with nothing assumed, it and what it seals", shut);
        *(match shut.as_str() {
            "CofibrationNotEntailed" => &mut counts.shut_refused,
            "ResourceLimit" => &mut counts.sealed_lost,
            _ => {
                let any_two = ask("any two of its type", any_two);
                assert!(
                    shut == any_two && (shut == "yes" || shut == "no"),
