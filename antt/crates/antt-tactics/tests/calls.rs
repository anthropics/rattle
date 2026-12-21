// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Calls of tactics through the core's task, with the kernel behind the door. This is a crate of its own, and it compiles
//! the very files of antt's tactics: so rustc holds that they get nothing that a plug-in's tactic does not.
#![allow(clippy::type_complexity)]

use antt_tree::call::{self, Answer, Around, Tactic, Task};
use antt_tree::finding::Kind;
use antt_tree::looks::Looks;
use antt_tree::rows::{self, Kernel};
use antt_tree::syntax::CallId;
use antt_tree::{Item, Place, Tree};
use common::T::{self, Call, N, Type};
use common::{HERE, World, app, here, lam, pi};

#[path = "../src/ours.rs"]
#[allow(dead_code, unused_imports, reason = "two of them are called here")]
mod ours;

use antt_tactics::{Given, Made, No, Res, Tc};
use antt_tactics::{lemma, list, matcher, motive, no, tc, walk, written};
use ours::*;

const NAMES: [&str; 2] = ["assumption", "search"];

struct Known<'a>(antt_tactics::Tactics<'a>, [Tactic; 2]);

impl call::Tactics for Known<'_> {
    fn tactic(&self, of: Item) -> Option<&Tactic> {
        let name = &self.0.looks.row(of).name;
        self.1.iter().find(|it| it.name == *name)
    }
    fn run(&self, tree: &Tree, call: CallId, task: &Task, around: &mut dyn Around) -> Answer {
        let row = self.tactic(tree[call].tactic).expect("a tactic");
        let search = row.name == "search";
        let code = antt_tactics::Code {
            options: if search { OF_SEARCH.into() } else { Vec::new() },
            steps: search.then_some(3),
            always_ends: !search,
            unread: false,
            tries_again: false,
            run: if search {
                &ours::search
            } else {
                &ours::assumption
            },
        };
        self.0
            .answer((tree, call, HERE), (row, &code), task, around)
    }
}

fn rows() -> [Tactic; 2] {
    let shape = |(list, only): (&[call::Takes], _)| call::Shape {
        takes: list.into(),
        only,
        states: false,
    };
    let list = &[call::Takes::List][..];
    NAMES.map(|it| Tactic {
        name: it.into(),
        shapes: [(list, false), (&[], false), (list, true), (&[], true)]
            .map(shape)
            .into(),
        form: call::Form::Task,
        reads: call::Reads::OfTheRest,
        by_hypotheses: true,
        matches: false,
        asks_for_its_goal: false,
        takes_constructors: true,
        leaves_unread: false,
        chooses_nothing: false,
        passes_over: false,
        sees_all: false,
    })
}

fn world() -> World {
    let mut w = World::new();
    for (name, k) in NAMES.into_iter().zip(0..) {
        w.add_row(name, rows::Kind::Tactic, Kernel::Tactic(k));
    }
    w
}

/// Whether the kernel has admitted the definition, or else the refusal's kind and place.
fn define(w: &mut World, name: &'static str, ty: &T, body: T) -> Result<(), (Kind, Place)> {
    let idle = Default::default();
    let (looks, session): (&dyn Looks, _) = (w, &w.session);
    let tactics = antt_tactics::Tactics {
        looks,
        session,
        idle: &idle,
        rows: &Default::default(),
    };
    let rows = rows();
    let (made, items) = w.run(&w.function(name, ty, body), &Known(tactics, rows));
    if let Some(no) = made.stop {
        assert_eq!(items, [""; 0]);
        return Err((no.kind(), no.at));
    }
    assert!(made.unsolved.is_empty() && items.iter().any(|it| it == name));
    w.keep(name, made);
    Ok(())
}

fn call(tactic: &'static str, only: bool, list: Option<T>) -> T {
    here(Call(tactic, only, list.map(Box::new)))
}

/// (A B : Type) → (A → B) → A → goal
fn toward(goal: T) -> T {
    let f = pi([("", N("A"))], N("B"));
    pi([("A", Type), ("B", Type), ("", f), ("", N("A"))], goal)
}

const NOT_FOUND: Result<(), (Kind, Place)> = Err((Kind::NoProofFound, HERE));

#[test]
fn assumption_takes_a_hypothesis_and_applies_none() {
    let body = || lam("A B f a", call("assumption", false, None));
    assert_eq!(define(&mut world(), "t", &toward(N("A")), body()), Ok(()));
    assert_eq!(
        define(&mut world(), "t", &toward(N("B")), body()),
        NOT_FOUND
    );
}

#[test]
fn assumption_goes_under_the_binders_of_its_goal() {
    let goal = pi([("", N("B")), ("", N("A"))], N("B"));
    let body = lam("A B f a", call("assumption", true, None));
    assert_eq!(define(&mut world(), "t", &toward(goal), body), Ok(()));
}

#[test]
fn only_puts_the_hypotheses_out_of_reach_but_for_those_listed() {
    let body = |list| lam("A B f a", call("assumption", true, list));
    let goal = toward(N("A"));
    assert_eq!(define(&mut world(), "t", &goal, body(None)), NOT_FOUND);
    assert_eq!(define(&mut world(), "t", &goal, body(Some(N("a")))), Ok(()));
}

#[test]
fn search_applies_hypotheses_and_opens_no_abstract_definition() {
    let body = lam("A B f a", call("search", false, None));
    assert_eq!(define(&mut world(), "t", &toward(N("B")), body), Ok(()));

    let mut w = world();
    w.opaque = true;
    let on_types = pi([("", Type)], Type);
    assert_eq!(define(&mut w, "Boxed", &on_types, lam("A", N("A"))), Ok(()));
    let boxes = pi([("A", Type), ("", N("A"))], app("Boxed", [N("A")]));
    let goal = toward(app("Boxed", [N("B")]));
    let ty = pi([("box", boxes)], goal.clone());
    let body = lam("box A B f a", call("search", false, None));
    assert_eq!(define(&mut w, "by_box", &ty, body), Ok(()));
    let body = lam("A B f a", call("search", false, None));
    assert_eq!(define(&mut w, "no_box", &goal, body), NOT_FOUND);
}

/// In the place of `search`: the entry is replaced by the innermost variable under a `let`, which an evaluation would take away.
struct Replaces<'a>(Known<'a>);

impl call::Tactics for Replaces<'_> {
    fn tactic(&self, of: Item) -> Option<&Tactic> {
        self.0.tactic(of)
    }
    fn run(&self, tree: &Tree, call: CallId, task: &Task, around: &mut dyn Around) -> Answer {
        use antt_tactics::{Code, Given, Is, Loaded, Made, Res, Tc};
        use antt_values::{Name, Node};
        fn run(tc: &mut Tc, given: Given) -> Res<Made> {
            let list = given.list.expect("a list");
            let Is::Term(it) = &list[0].is else {
                unreachable!("a term")
            };
            let (x, ty) = (tc.mk(Node::Var(0)), tc.m.eval_in(tc.cx.env, it.ty));
            let by = tc.m.out().let_in(Name(0), it.ty, x, x);
            tc.replaced(it.text, [it.term, by], ty);
            Ok(Made::of(by))
        }
        let (options, always_ends, unread) = (Vec::new(), true, false);
        let code = Code {
            options,
            steps: None,
            always_ends,
            unread,
            tries_again: false,
            run: &run,
        };
        let row = self.tactic(tree[call].tactic).expect("a tactic");
        let answer = (self.0.0).answer((tree, call, HERE), (row, &code), task, around);
        let call::Said::Term(it) = &answer.said else {
            unreachable!("a term")
        };
        let as_written = self.0.0.inside(task, |m, _, _| {
            let terms = Loaded::of(m, &it.nodes, |f| it.clone().each_root(f));
            let Node::Ext(1, _, [_, [_, end]]) = m.node(terms.at(it.dropped[0].2)) else {
                unreachable!("a path")
            };
            *end == m.shift(terms.at(it.term), 1)
        });
        assert_eq!(as_written, Ok(true));
        answer
    }
}

#[test]
fn the_kernel_holds_what_replaces_a_term_to_it_as_it_is_written() {
    let ty = pi([("A", Type), ("", N("A")), ("", N("A"))], N("A"));
    for (entry, holds) in [("b", true), ("a", false)] {
        let (w, idle) = (world(), Default::default());
        let tactics = antt_tactics::Tactics {
            looks: &w,
            session: &w.session,
            idle: &idle,
            rows: &Default::default(),
        };
        let rows = rows();
        let body = lam("A a b", call("search", true, Some(N(entry))));
        let (made, _) = w.run(&w.function("t", &ty, body), &Replaces(Known(tactics, rows)));
        assert_eq!(made.stop.is_none(), holds, "{entry}");
    }
}

/// A host in small: it lowers terms to trees, keeps rows, and puts parts to the kernel.
mod common {

    use antt_judge::Kernel as Judge;
    use antt_refiner::{Worker, group};
    use antt_tree::call::Tactics;
    use antt_tree::finding::{KernelKind, Limit, Said};
    use antt_tree::ids::{Ref, Sort, Table};
    use antt_tree::looks::{Around, Late, Looks, Mark, Prim};
    use antt_tree::made::{Answer, Ask, Made, Mode, Part};
    use antt_tree::rows::{self, Derived, Kernel, Row};
    use antt_tree::syntax::{self as s, BinderKind, List, Tm, TmId};
    use antt_tree::{Item, Name, Place, Tree};
    use antt_values::Session;
    use std::cell::{Cell, OnceCell, RefCell};

    #[derive(Clone)]
    pub enum T {
        /// a variable, else an earlier declaration
        N(&'static str),
        Type,
        /// a tactic, whether `only` is written, and its list if it has one
        Call(&'static str, bool, Option<Box<T>>),
        /// the empty name binds nothing
        Pi(Vec<(&'static str, T)>, Box<T>),
        /// the variables, apart by spaces
        Lam(&'static str, Box<T>),
        App(&'static str, Vec<T>),
        /// the term at [`HERE`]
        Here(Box<T>),
    }

    pub const HERE: Place = Place { start: 7, end: 9 };

    pub fn pi<const N: usize>(binders: [(&'static str, T); N], end: T) -> T {
        T::Pi(binders.into(), end.into())
    }

    pub fn lam(vars: &'static str, body: T) -> T {
        T::Lam(vars, body.into())
    }

    pub fn app<const N: usize>(head: &'static str, args: [T; N]) -> T {
        T::App(head, args.into())
    }

    pub fn here(t: T) -> T {
        T::Here(t.into())
    }

    struct Lower<'a> {
        rows: &'a [Row],
        tree: Tree,
        names: Vec<&'static str>,
        scope: Vec<(&'static str, s::Var)>,
    }

    impl Lower<'_> {
        fn name(&mut self, text: &'static str) -> Name {
            if let Some(k) = self.names.iter().position(|it| *it == text) {
                return Name::new(k);
            }
            self.names.push(text);
            self.tree.add_name(text)
        }

