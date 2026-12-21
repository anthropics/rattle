










































                            kind: BinderKind::Explicit,
                            ty,
                            vars: self.tree.add_list(var),
                        args: self.tree.add_list(args),
                        kind: s::ArgKind::Explicit(self.term(it)),
                        let ty = self.term(ty);
                        let var = (!x.is_empty()).then(|| self.bind(x));
                        name_at: Place::default(),
                        options: List::EMPTY,
                        own: None,
                        s::Binder {
                        self.parts[usize::from(id)].get_or_init(|| part.bytes.clone());
                        shape: 2 * u32::from(*only) + u32::from(list.is_none()),
                        slots: depth as u32,
                        tactic: self.item(tactic),
                        upto: Place::default(),
                        }
                    ..Default::default()
                    advice: true,
                    allow_holes: false,
                    Answer::Yes
                    ask: Ask::Whole,
                    asked: Default::default(),
                    bytes: 1 << 28,
                    floor: (&raw const here).addr() - (1 << 20),
                    hovers: false,
                    if let [1..=3, id, ..] = part.bytes[..] {
                    let args = Vec::from_iter(args.iter().map(|it| s::Arg {
                    let args = Vec::from_iter(list.iter().map(|it| self.term(it)));
                    let binders = self.tree.add_list(vars.into_iter().map(s::LamBinder::Var));
                    let binders = Vec::from_iter(binders.iter().map(each));
                    let call = s::Call {
                    let each = |(x, ty): &(&'static str, T)| {
                    let head = self.term(&T::N(head));
                    let t = self.term(t);
                    let vars = Vec::from_iter(vars.split(' ').map(|x| self.bind(x)));
                    None => Tm::Global(self.item(x), Default::default()),
                    opaque: self.opaque,
                    probe: None,
                    return t;
                    self.admitted.borrow_mut().push(part.name.clone());
                    self.tree.set_tm(t, self.tree[t], HERE, self.tree.marks(t));
                    Some(it) => Tm::Var(it.1),
                    steps: 1 << 24,
                    Tm::App(head, self.tree.add_list(args))
                    Tm::Call(self.tree.add_call(call))
                    Tm::Lam(binders, self.term(body))
                    Tm::Pi(self.tree.add_list(binders), self.term(end))
                    }
                    }));
                    };
                    };
                &ours::assumption
                &ours::search
                0 => {
                1 => Answer::Differ,
                2 => Answer::No(KernelKind::TypeMismatch, Said(0), None),
                _ => Answer::Limit(Limit::Steps, Said(0)),
                admitted: RefCell::default(),
                around: Around::default(),
                at,
                at: Place::default(),
                axiom: false,
                blocks: Vec::new(),
                body,
                bounds: List::EMPTY,
                determined: Vec::new(),
                instance: false,
                instance: false,
                it => it,
                items.into_iter().filter(|it| !it.is_empty()).collect(),
                judge: Judge::open(),
                kernel,
                Kernel::Sealed(d) => Kernel::Def(d),
                kind,
                kind: s::DeclKind::Function { ty, clauses },
                lends: Vec::new(),
                level_bounds: Vec::new(),
                level_names: Vec::new(),
                levels: List::EMPTY,
                made,
                mode: Mode {
                name,
                name: name.into(),
                name: s::Label { name, at },
                names: [const { OnceCell::new() }; IDS],
                names: Vec::new(),
                next: Cell::new(1),
                opaque: false,
                origin: s::Origin::Written,
                origin: s::Origin::Written,
                parts: [const { OnceCell::new() }; IDS],
                pats: None,
                pattern: false,
                private: false,
                private: false,
                return Name::new(k);
                rows: &self.rows,
                rows: Vec::new(),
                scope: Vec::new(),
                sealing: s::Sealing {
                session: Session::new(),
                set: Vec::new(),
                slot: self.scope.len() as u32,
                slots: 0,
                T::App(head, args) => {
                T::Call(tactic, only, list) => {
                T::Here(t) => {
                T::Lam(vars, body) => {
                T::N(x) => match self.scope.iter().rev().find(|it| it.0 == *x) {
                T::Pi(binders, end) => {
                T::Type => Tm::Type(self.tree.add_level(s::Level::Num(0))),
                telescope: Vec::new(),
                tree: Tree::default(),
                unfoldable: false,
                unreachable!("a path")
                unreachable!("a term")
                wheres: List::EMPTY,
                }
                }
                }
                }
                }
                }
                },
                },
                },
            &[]
            &self.around
            &self.rows[g.0 as usize]
            (
            (id, id.into())
            (row.telescope, row.determined) = (it.telescope, it.determined);
            )
            *end == m.shift(terms.at(it.term), 1)
            .answer((tree, call, HERE), (row, &code), task, around)
            .into(),
            .map(shape)
            always_ends,
            always_ends: !search,
            assert!(self.judge.connect().exchange(&frame, 0, &mut answer));
            assert_eq!(made.broke, [""; 0]);
            false
            found.map(|k| Item(k as u32))
            idle: &idle,
            if let Some(k) = self.names.iter().position(|it| *it == text) {
            Item(k.expect("a name in scope") as u32)
            Late::NotYet
            let (limits, mut answer) = ([0x80, 0x80, 0x40, 0x80, 0x80, 0x40], Vec::new());
            let (mut tree, at) = (l.tree, Place::default());
            let (ty, body, name) = (l.term(ty), l.term(&body), l.name(name));
            let (x, ty) = (tc.mk(Node::Var(0)), tc.m.eval_in(tc.cx.env, it.ty));
            let by = tc.m.out().let_in(Name(0), it.ty, x, x);
            let clauses = tree.add_list([s::Clause {
            let depth = self.scope.len();
            let found = self.rows.iter().position(|g| plain(g.kernel) == plain(it));
            let frame = [&limits, &part.bytes[..]].concat();
            let from = self.admitted.borrow().len();
            let here = 0u8;
            let id = self.next.replace(self.next.get() + 1);
            let Is::Term(it) = &list[0].is else {
            let it = made.rows.remove(0);
            let items = self.admitted.borrow()[from..].to_vec();
            let k = self.rows.iter().position(|it| it.name == name);
            let list = given.list.expect("a list");
            let made = group(worker, tree, self, tactics, &self.mode);
            let mut l = Lower {
            let name = self.name(text);
            let Node::Ext(1, _, [_, [_, end]]) = m.node(terms.at(it.dropped[0].2)) else {
            let plain = |it| match it {
            let row = self.add_row(name, rows::Kind::Def, it.kernel);
            let terms = Loaded::of(m, &it.nodes, |f| it.clone().each_root(f));
            let tm = match t {
            let worker = &mut Worker::new(&self.session);
            let x = self.tree.add_var(s::VarInfo {
            looks: &w,
            Mark(self.admitted.borrow().len() as u32)
            match answer[0] {
            matches!(asked, NoClausesKept | KeepsOtherwise).then_some(1)
            None
            None
            None
            None
            None
            None
            Ok(Made::of(by))
            options,
            options: if search { OF_SEARCH.into() } else { Vec::new() },
            rows: &Default::default(),
            run: &run,
            run: if search {
            self.admitted.borrow().iter().any(|it| it == whole)
            self.admitted.borrow_mut().truncate(mark.0 as usize);
            self.names.push(text);
            self.names[id as usize].get_or_init(|| whole.into());
            self.names[it.1 as usize].get().expect("a name")
            self.parts[it.1 as usize].get().expect("an item")
            self.rows.last_mut().expect("a row")
            self.rows.push(Row {
            self.scope.push((text, x));
            self.scope.truncate(depth);
            self.tree.add_name(text)
            self.tree.add_tm(tm, Place::default(), Default::default())
            session: &w.session,
            steps: None,
            steps: search.then_some(3),
            tc.replaced(it.text, [it.term, by], ty);
            tree
            tree.add_decl(s::Decl {
            tries_again: false,
            tries_again: false,
            true
            true
            unreachable!("a term")
            unread,
            unread: false,
            use antt_tree::looks::ForATest::{KeepsOtherwise, NoClausesKept};
            Vec::new()
            World {
            x
            }
            }
            }
            } else {
            });
            });
            });
            },
            };
            };
            };
            };
            };
            }]);
        /// `name : ty` and `name = body`.
        /// a tactic, whether `only` is written, and its list if it has one
        /// a variable, else an earlier declaration
        /// the empty name binds nothing
        /// the names of the parts that the kernel has admitted and that stand
        /// the next function is abstract
        /// The row of a function that was admitted.
        /// the term at [`HERE`]
        /// the variables, apart by spaces
        /// What the core makes of the group, and the names of the items that stand for it in the kernel.
        admitted: RefCell<Vec<String>>,
        answer
        App(&'static str, Vec<T>),
        around: Around,
        asks_for_its_goal: false,
        assert_eq!(as_written, Ok(true));
        assert_eq!(items, [""; 0]);
        assert_eq!(made.stop.is_none(), holds, "{entry}");
        by_hypotheses: true,
        Call(&'static str, bool, Option<Box<T>>),
        chooses_nothing: false,
        define(&mut world(), "t", &toward(N("B")), body()),
        fn around(&self) -> &Around {
        fn at_home(&self, _: Item) -> bool {
        fn back_to(&self, mark: Mark) {
        fn bind(&mut self, text: &'static str) -> s::Var {
        fn bindings(&self, _: usize) -> Vec<(Ref, Vec<u8>)> {
        fn built_in(&self, _: &str) -> Option<u32> {
        fn constructor_named(&self, _: Item, _: &str) -> Option<Item> {
        fn constructors(&self, _: Item) -> &[Item] {
        fn derived(&self, _: Sort) -> Option<&Derived> {
        fn felt(&self, _: Limit) {}
        fn field(&self, _: u32, _: u32) -> Option<Item> {
        fn for_a_test(&self, asked: antt_tree::looks::ForATest) -> Option<u64> {
        fn has_read(&self, _: &[(u8, u32)]) -> bool {
        fn instances_are_read(&self, _: Option<u32>) {}
        fn item(&self, it: Ref) -> &[u8] {
        fn item(&self, name: &str) -> Item {
        fn late(&self, _: u32) -> Late<'_> {
        fn literals(&self, _: &str) -> Option<Sort> {
        fn mark(&self) -> Mark {
        fn name(&mut self, text: &'static str) -> Name {
        fn name_of(&self, it: Ref) -> &str {
        fn name_taken(&self, whole: &str) -> bool {
        fn new_item(&self, _: Table, whole: &str) -> (u32, u128) {
        fn prim(&self) -> Option<Prim> {
        fn put(&self, part: &Part) -> Answer {
        fn row(&self, g: Item) -> &Row {
        fn row_of(&self, it: Kernel) -> Option<Item> {
        fn run(tc: &mut Tc, given: Given) -> Res<Made> {
        fn stands_by_its_signature(&self, _: u32) -> bool {
        fn term(&mut self, t: &T) -> TmId {
        form: call::Form::Task,
        Here(Box<T>),
        idle: &idle,
        judge: Judge,
        Lam(&'static str, Box<T>),
        leaves_unread: false,
        let (made, _) = w.run(&w.function("t", &ty, body), &Replaces(Known(tactics, rows)));
        let (options, always_ends, unread) = (Vec::new(), true, false);
        let (w, idle) = (world(), Default::default());
        let answer = (self.0.0).answer((tree, call, HERE), (row, &code), task, around);
        let as_written = self.0.0.inside(task, |m, _, _| {
        let body = lam("A a b", call("search", true, Some(N(entry))));
        let call::Said::Term(it) = &answer.said else {
        let code = antt_tactics::Code {
        let code = Code {
        let name = &self.0.looks.row(of).name;
        let row = self.tactic(tree[call].tactic).expect("a tactic");
        let row = self.tactic(tree[call].tactic).expect("a tactic");
        let rows = rows();
        let search = row.name == "search";
        let tactics = antt_tactics::Tactics {
        looks,
        matches: false,
        mode: Mode,
        N(&'static str),
        name: it.into(),
        names: [OnceCell<String>; IDS],
        names: Vec<&'static str>,
        next: Cell<u32>,
        NOT_FOUND
        only,
        parts: [OnceCell<Vec<u8>>; IDS],
        passes_over: false,
        Pi(Vec<(&'static str, T)>, Box<T>),
        pub fn add_row(&mut self, name: &str, kind: rows::Kind, kernel: Kernel) -> &mut Row {
        pub fn function(&self, name: &'static str, ty: &T, body: T) -> Tree {
        pub fn keep(&mut self, name: &str, mut made: Made) {
        pub fn new() -> World {
        pub fn run(&self, tree: &Tree, tactics: &dyn Tactics) -> (Made, Vec<String>) {
        pub opaque: bool,
        pub session: Session,
        reads: call::Reads::OfTheRest,
        return Err((no.kind(), no.at));
        rows: &'a [Row],
        rows: &Default::default(),
        rows: Vec<Row>,
        scope: Vec<(&'static str, s::Var)>,
        sees_all: false,
        self.0
        self.0.tactic(of)
        self.1.iter().find(|it| it.name == *name)
        session,
        shapes: [(list, false), (&[], false), (list, true), (&[], true)]
        states: false,
        T::App(head, args.into())
        T::Here(t.into())
        T::Lam(vars, body.into())
        T::Pi(binders.into(), end.into())
        takes: list.into(),
        takes_constructors: true,
        tree: Tree,
        Type,
        use antt_tactics::{Code, Given, Is, Loaded, Made, Res, Tc};
        use antt_values::{Name, Node};
        w.add_row(name, rows::Kind::Tactic, Kernel::Tactic(k));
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
        }
        }
        }
        }
        }
        }
        }
        }
        }
        });
        };
        };
        };
        };
    #[derive(Clone)]
    );
    /// Ids lie below this, so that each is one byte of the wire.
    assert!(made.unsolved.is_empty() && items.iter().any(|it| it == name));
    assert_eq!(
    assert_eq!(define(&mut w, "Boxed", &on_types, lam("A", N("A"))), Ok(()));
    assert_eq!(define(&mut w, "by_box", &ty, body), Ok(()));
    assert_eq!(define(&mut w, "no_box", &goal, body), NOT_FOUND);
    assert_eq!(define(&mut world(), "t", &goal, body(None)), NOT_FOUND);
    assert_eq!(define(&mut world(), "t", &goal, body(Some(N("a")))), Ok(()));
    assert_eq!(define(&mut world(), "t", &toward(goal), body), Ok(()));
    assert_eq!(define(&mut world(), "t", &toward(N("A")), body()), Ok(()));
    assert_eq!(define(&mut world(), "t", &toward(N("B")), body), Ok(()));
    const IDS: usize = 128;
    fn run(&self, tree: &Tree, call: CallId, task: &Task, around: &mut dyn Around) -> Answer {
    fn run(&self, tree: &Tree, call: CallId, task: &Task, around: &mut dyn Around) -> Answer {
    fn tactic(&self, of: Item) -> Option<&Tactic> {
    fn tactic(&self, of: Item) -> Option<&Tactic> {
    for (entry, holds) in [("b", true), ("a", false)] {
    for (name, k) in NAMES.into_iter().zip(0..) {
    here(Call(tactic, only, list.map(Box::new)))
    if let Some(no) = made.stop {
    impl Looks for World {
    impl Lower<'_> {
    impl World {
    let (looks, session): (&dyn Looks, _) = (w, &w.session);
    let (made, items) = w.run(&w.function(name, ty, body), &Known(tactics, rows));
    let body = lam("A B f a", call("assumption", true, None));
    let body = lam("A B f a", call("search", false, None));
    let body = lam("A B f a", call("search", false, None));
    let body = lam("box A B f a", call("search", false, None));
    let body = |list| lam("A B f a", call("assumption", true, list));
    let body = || lam("A B f a", call("assumption", false, None));
    let boxes = pi([("A", Type), ("", N("A"))], app("Boxed", [N("A")]));
    let f = pi([("", N("A"))], N("B"));
    let goal = pi([("", N("B")), ("", N("A"))], N("B"));
    let goal = toward(app("Boxed", [N("B")]));
    let goal = toward(N("A"));
    let idle = Default::default();
    let list = &[call::Takes::List][..];
    let mut w = world();
    let mut w = World::new();
    let on_types = pi([("", Type)], Type);
    let rows = rows();
    let shape = |(list, only): (&[call::Takes], _)| call::Shape {
    let tactics = antt_tactics::Tactics {
    let ty = pi([("A", Type), ("", N("A")), ("", N("A"))], N("A"));
    let ty = pi([("box", boxes)], goal.clone());
    NAMES.map(|it| Tactic {
    Ok(())
    pi([("A", Type), ("B", Type), ("", f), ("", N("A"))], goal)
    pub const HERE: Place = Place { start: 7, end: 9 };
    pub enum T {
    pub fn app<const N: usize>(head: &'static str, args: [T; N]) -> T {
    pub fn here(t: T) -> T {
    pub fn lam(vars: &'static str, body: T) -> T {
    pub fn pi<const N: usize>(binders: [(&'static str, T); N], end: T) -> T {
    pub struct World {
    struct Lower<'a> {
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
    w
    w.keep(name, made);
    w.opaque = true;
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
    })
    };
    };
#![allow(clippy::type_complexity)]
#[allow(dead_code, unused_imports, reason = "two of them are called here")]
#[path = "../src/ours.rs"]
#[test]
#[test]
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Calls of tactics through the core's task, with the kernel behind the door. This is a crate of its own, and it compiles
//! the very files of antt's tactics: so rustc holds that they get nothing that a plug-in's tactic does not.
/// (A B : Type) → (A → B) → A → goal
/// A host in small: it lowers terms to trees, keeps rows, and puts parts to the kernel.
/// In the place of `search`: the entry is replaced by the innermost variable under a `let`, which an evaluation would take away.
/// Whether the kernel has admitted the definition, or else the refusal's kind and place.
const NAMES: [&str; 2] = ["assumption", "search"];
const NOT_FOUND: Result<(), (Kind, Place)> = Err((Kind::NoProofFound, HERE));
fn assumption_goes_under_the_binders_of_its_goal() {
fn assumption_takes_a_hypothesis_and_applies_none() {
fn call(tactic: &'static str, only: bool, list: Option<T>) -> T {
fn define(w: &mut World, name: &'static str, ty: &T, body: T) -> Result<(), (Kind, Place)> {
fn only_puts_the_hypotheses_out_of_reach_but_for_those_listed() {
fn rows() -> [Tactic; 2] {
fn search_applies_hypotheses_and_opens_no_abstract_definition() {
fn the_kernel_holds_what_replaces_a_term_to_it_as_it_is_written() {
fn toward(goal: T) -> T {
fn world() -> World {
impl call::Tactics for Known<'_> {
impl call::Tactics for Replaces<'_> {
mod common {
mod ours;
struct Known<'a>(antt_tactics::Tactics<'a>, [Tactic; 2]);
struct Replaces<'a>(Known<'a>);
use antt_tactics::{Given, Made, No, Res, Tc};
use antt_tactics::{lemma, list, matcher, motive, no, tc, walk, written};
use antt_tree::call::{self, Answer, Around, Tactic, Task};
use antt_tree::finding::Kind;
use antt_tree::looks::Looks;
use antt_tree::rows::{self, Kernel};
use antt_tree::syntax::CallId;
use antt_tree::{Item, Place, Tree};
use common::T::{self, Call, N, Type};
use common::{HERE, World, app, here, lam, pi};
use ours::*;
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
