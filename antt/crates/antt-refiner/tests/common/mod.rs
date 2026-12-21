// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A host in small: it lowers terms to trees, keeps rows, and puts parts to the kernel.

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
    /// a variable, else the declaration itself, else an earlier one
    N(&'static str),
    Type,
    Blank,
    Hole,
    /// `{x}` is implicit, and the empty name binds nothing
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
    own: &'static str,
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

    fn label(&mut self, text: &'static str) -> s::Label {
        let (name, at) = (self.name(text), Place::default());
        s::Label { name, at }
    }

    fn bind(&mut self, text: &'static str) -> s::Var {
        let name = self.name(text);
        let x = self.tree.add_var(s::VarInfo {
            name,
            at: Place::default(),
            slot: self.scope.len() as u32,
            origin: s::Origin::Written,
            instance: false,
        });
        self.scope.push((text, x));
        x
    }

    fn item(&self, name: &str) -> Option<(Item, &Row)> {
        let k = self.rows.iter().position(|it| it.name == name)?;
        Some((Item(k as u32), &self.rows[k]))
    }

    fn term(&mut self, t: &T) -> TmId {
        let depth = self.scope.len();
        let tm = match t {
            T::Here(t) => {
                let t = self.term(t);
                self.tree.set_tm(t, self.tree[t], HERE, self.tree.marks(t));
                return t;
            }
            T::N(x) => match self.scope.iter().rev().find(|it| it.0 == *x) {
                Some(it) => Tm::Var(it.1),
                None if *x == self.own => Tm::Sibling(s::DeclId::new(0)),
                None => match self.item(x).expect("a name in scope") {
                    (c, row) if matches!(row.kernel, Kernel::Con(_)) => {
                        Tm::Con(self.tree.add_list([c]))
                    }
                    (g, _) => Tm::Global(g, Default::default()),
                },
            },
            T::Type => Tm::Type(self.tree.add_level(s::Level::Num(0))),
            T::Blank => Tm::Blank,
            T::Hole => Tm::Hole {
                name: None,
                contents: None,
            },
            T::Pi(binders, end) => {
                let each = |(x, ty): &(&'static str, T)| {
                    let (ty, bare) = (self.term(ty), x.trim_matches(['{', '}']));
                    let var = (!x.is_empty()).then(|| self.bind(bare));
                    s::Binder {
                        kind: [BinderKind::Implicit, BinderKind::Explicit][usize::from(bare == *x)],
                        vars: self.tree.add_list(var),
                        ty,
                    }
                };
                let binders = Vec::from_iter(binders.iter().map(each));
                Tm::Pi(self.tree.add_list(binders), self.term(end))
            }
            T::Lam(vars, body) => {
                let vars = Vec::from_iter(vars.split(' ').map(|x| self.bind(x)));
                let binders = self.tree.add_list(vars.into_iter().map(s::LamBinder::Var));
                Tm::Lam(binders, self.term(body))
            }
            T::App(head, args) => {
                let head = self.term(&T::N(head));
                let args = Vec::from_iter(args.iter().map(|it| s::Arg {
                    kind: s::ArgKind::Explicit(self.term(it)),
                    upto: Place::default(),
                }));
                Tm::App(head, self.tree.add_list(args))
            }
        };
        self.scope.truncate(depth);
        self.tree.add_tm(tm, Place::default(), Default::default())
    }

    /// A constructor over patterns, or a variable.
    fn pattern(&mut self, t: &T) -> s::ArgPat {
        let (head, args) = match t {
            T::N(x) => (*x, &[][..]),
            T::App(c, args) => (*c, &args[..]),
            _ => panic!("a pattern"),
        };
        let pat = match self.item(head).map(|it| it.0) {
            None => s::Pat::Var(self.bind(head)),
            Some(c) => {
                let args = Vec::from_iter(args.iter().map(|it| self.pattern(it)));
                let head = s::PatHead::Con(self.tree.add_list([c]));
                s::Pat::Con(head, self.tree.add_list(args))
            }
        };
        s::ArgPat::Explicit(self.tree.add_pat(pat, Place::default()))
    }

    fn declares(mut self, kind: s::DeclKind, opaque: bool) -> Tree {
        let name = self.label(self.own);
        self.tree.add_decl(s::Decl {
            name,
            origin: s::Origin::Written,
            kind,
            private: false,
            sealing: s::Sealing {
                opaque,
                ..Default::default()
            },
            levels: List::EMPTY,
            bounds: List::EMPTY,
            slots: 0,
        });
        self.tree
    }
}

/// Ids lie below this, so that each is one byte of the wire.
const IDS: usize = 128;

pub struct World {
    pub session: Session,
    pub mode: Mode,
    /// the next function is abstract
    pub opaque: bool,
    judge: Judge,
    around: Around,
    rows: Vec<Row>,
    /// by the row of the sort
    cons: Vec<(Item, Vec<Item>)>,
    next: Cell<u32>,
    names: [OnceCell<String>; IDS],
    parts: [OnceCell<Vec<u8>>; IDS],
    /// the names of the parts that the kernel has admitted and that stand
    admitted: RefCell<Vec<String>>,
}

impl World {
    pub fn new() -> World {
        let here = 0u8;
        World {
            session: Session::new(),
            mode: Mode {
                ask: Ask::Whole,
                allow_holes: false,
