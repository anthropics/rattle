


























                        kind: [BinderKind::Implicit, BinderKind::Explicit][usize::from(bare == *x)],
                        Tm::Con(self.tree.add_list([c]))
                        ty,
                        vars: self.tree.add_list(var),
                    (c, row) if matches!(row.kernel, Kernel::Con(_)) => {
                    (g, _) => Tm::Global(g, Default::default()),
                    kind: s::ArgKind::Explicit(self.term(it)),
                    let (ty, bare) = (self.term(ty), x.trim_matches(['{', '}']));
                    let var = (!x.is_empty()).then(|| self.bind(bare));
                    s::Binder {
                    self.parts[usize::from(id)].get_or_init(|| part.bytes.clone());
                    upto: Place::default(),
                    }
                    }
                ..Default::default()
                _ => rows::Kind::Def,
                advice: true,
                allow_holes: false,
                Answer::Yes
                ask: Ask::Whole,
                asked: Default::default(),
                at: Place::default(),
                body: l.term(body),
                bytes: 1 << 28,
                contents: None,
                floor: (&raw const here).addr() - (1 << 20),
                hovers: false,
                if let [1..=3, id, ..] = part.bytes[..] {
                Kernel::Con(_) => rows::Kind::Con { sort },
                Kernel::Sort(_) => rows::Kind::Sort,
                let args = Vec::from_iter(args.iter().map(|it| s::Arg {
                let args = Vec::from_iter(args.iter().map(|it| self.pattern(it)));
                let binders = self.tree.add_list(vars.into_iter().map(s::LamBinder::Var));
                let binders = Vec::from_iter(binders.iter().map(each));
                let each = |(x, ty): &(&'static str, T)| {
                let head = s::PatHead::Con(self.tree.add_list([c]));
                let head = self.term(&T::N(head));
                let t = self.term(t);
                let vars = Vec::from_iter(vars.split(' ').map(|x| self.bind(x)));
                name: None,
                None => match self.item(x).expect("a name in scope") {
                None if *x == self.own => Tm::Sibling(s::DeclId::new(0)),
                opaque,
                pats: (!all.is_empty()).then(|| l.tree.add_list(all)),
                probe: None,
                return t;
                s::Pat::Con(head, self.tree.add_list(args))
                self.admitted.borrow_mut().push(part.name.clone());
                self.tree.set_tm(t, self.tree[t], HERE, self.tree.marks(t));
                Some(it) => Tm::Var(it.1),
                steps: 1 << 24,
                Tm::App(head, self.tree.add_list(args))
                Tm::Lam(binders, self.term(body))
                Tm::Pi(self.tree.add_list(binders), self.term(end))
                wheres: List::EMPTY,
                }
                }));
                },
                };
            (row.telescope, row.determined) = (it.telescope, it.determined);
            0 => {
            1 => Answer::Differ,
            2 => Answer::No(KernelKind::TypeMismatch, Said(0), None),
            _ => Answer::Limit(Limit::Steps, Said(0)),
            _ => panic!("a pattern"),
            admitted: RefCell::default(),
            around: Around::default(),
            at: Place::default(),
            axiom: false,
            blocks: Vec::new(),
            bounds: List::EMPTY,
            cons: Vec::new(),
            determined: Vec::new(),
            instance: false,
            instance: false,
            it => it,
            items.into_iter().filter(|it| !it.is_empty()).collect(),
            judge: Judge::open(),
            kernel,
            Kernel::Sealed(d) => Kernel::Def(d),
            kind,
            kind,
            l.scope.clear();
            lends: Vec::new(),
            let all = Vec::from_iter(pats.iter().map(|it| l.pattern(it)));
            let kind = match it.kernel {
            let row = self.add_row(name, kind, it.kernel);
            level_bounds: Vec::new(),
            level_names: Vec::new(),
            levels: List::EMPTY,
            made,
            mode: Mode {
            name,
            name,
            name: l.label(c),
            name: name.into(),
            names: [const { OnceCell::new() }; IDS],
            names: Vec::new(),
            next: Cell::new(1),
            None => s::Pat::Var(self.bind(head)),
            opaque: false,
            origin: s::Origin::Written,
            origin: s::Origin::Written,
            own,
            parts: [const { OnceCell::new() }; IDS],
            pattern: false,
            private: false,
            private: false,
            return Name::new(k);
            rows: &self.rows,
            rows: Vec::new(),
            s::Clause {
            scope: Vec::new(),
            sealing: s::Sealing {
            session: Session::new(),
            set: Vec::new(),
            slot: self.scope.len() as u32,
            slots: 0,
            Some(c) => {
            T::App(c, args) => (*c, &args[..]),
            T::App(head, args) => {
            T::Blank => Tm::Blank,
            T::Here(t) => {
            T::Hole => Tm::Hole {
            T::Lam(vars, body) => {
            T::N(x) => (*x, &[][..]),
            T::N(x) => match self.scope.iter().rev().find(|it| it.0 == *x) {
            T::Pi(binders, end) => {
            T::Type => Tm::Type(self.tree.add_level(s::Level::Num(0))),
            telescope: Vec::new(),
            tree: Tree::default(),
            ty: l.term(ty),
            unfoldable: false,
            }
            }
            }
            }
            }
            }
            }
            },
            },
            },
            },
            };
        &self.around
        &self.cons.iter().find(|it| it.0 == sort).expect("a sort").1
        &self.rows[g.0 as usize]
        (
        (id, id.into())
        )
        all.find(|&c| self.row(c).name == name)
        assert!(self.judge.connect().exchange(&frame, 0, &mut answer));
        assert_eq!((&made.stop, made.rows.len()), (&None, names.len()));
        assert_eq!(made.broke, [""; 0]);
        false
        for (name, it) in names.iter().zip(made.rows) {
        found.map(|k| Item(k as u32))
        if let Some(k) = self.names.iter().position(|it| *it == text) {
        l.declares(s::DeclKind::Data { params, ty, cons }, false)
        l.declares(s::DeclKind::Function { ty, clauses }, self.opaque)
        Late::NotYet
        let (head, args) = match t {
        let (limits, mut answer) = ([0x80, 0x80, 0x40, 0x80, 0x80, 0x40], Vec::new());
        let (name, at) = (self.name(text), Place::default());
        let (params, cons) = (List::EMPTY, l.tree.add_list(cons));
        let clauses = l.tree.add_list(clauses);
        let clauses = Vec::from_iter(clauses.iter().map(each));
        let cons = (sort.0 + 1..self.rows.len() as u32).map(Item);
        let cons = Vec::from_iter(cons.iter().map(|(c, ty)| s::Con {
        let depth = self.scope.len();
        let each = |(pats, body): &(&[T], T)| {
        let found = self.rows.iter().position(|g| plain(g.kernel) == plain(it));
        let frame = [&limits, &part.bytes[..]].concat();
        let from = self.admitted.borrow().len();
        let here = 0u8;
        let id = self.next.replace(self.next.get() + 1);
        let items = self.admitted.borrow()[from..].to_vec();
        let k = self.rows.iter().position(|it| it.name == name)?;
        let made = group(worker, tree, self, tactics, &self.mode);
        let mut all = self.constructors(sort).iter().copied();
        let mut l = self.lower(name);
        let mut l = self.lower(name);
        let name = self.label(self.own);
        let name = self.name(text);
        let pat = match self.item(head).map(|it| it.0) {
        let plain = |it| match it {
        let sort = Item(self.rows.len() as u32);
        let tm = match t {
        let ty = l.term(&T::Type);
        let ty = l.term(ty);
        let worker = &mut Worker::new(&self.session);
        let x = self.tree.add_var(s::VarInfo {
        Lower {
        Mark(self.admitted.borrow().len() as u32)
        match answer[0] {
        matches!(asked, NoClausesKept | KeepsOtherwise).then_some(1)
        None
        None
        None
        None
        None
        s::ArgPat::Explicit(self.tree.add_pat(pat, Place::default()))
        s::Label { name, at }
        self.admitted.borrow().iter().any(|it| it == whole)
        self.admitted.borrow_mut().truncate(mark.0 as usize);
        self.cons.push((sort, cons.collect()));
        self.names.push(text);
        self.names[id as usize].get_or_init(|| whole.into());
        self.names[it.1 as usize].get().expect("a name")
        self.parts[it.1 as usize].get().expect("an item")
        self.rows.last_mut().expect("a row")
        self.rows.push(Row {
        self.scope.push((text, x));
        self.scope.truncate(depth);
        self.tree
        self.tree.add_decl(s::Decl {
        self.tree.add_name(text)
        self.tree.add_tm(tm, Place::default(), Default::default())
        Some((Item(k as u32), &self.rows[k]))
        true
        true
        use antt_tree::looks::ForATest::{KeepsOtherwise, NoClausesKept};
        Vec::new()
        World {
        x
        }
        }
        }
        }
        }
        }));
        });
        });
        });
        };
        };
        };
        };
        };
    /// (It has no `Prim` with which to state clauses.)
    /// `name : ty`, and a clause for each list of patterns; with none, `name = body`.
    /// `{x}` is implicit, and the empty name binds nothing
    /// A constructor over patterns, or a variable.
    /// A data type in the lowest universe, with no parameter.
    /// a variable, else the declaration itself, else an earlier one
    /// by the row of the sort
    /// the names of the parts that the kernel has admitted and that stand
    /// the next function is abstract
    /// The rows of a group that was admitted, under these names.
    /// the term at [`HERE`]
    /// the variables, apart by spaces
    /// What the core makes of the group, and the names of the items that stand for it in the kernel.
    admitted: RefCell<Vec<String>>,
    App(&'static str, Vec<T>),
    around: Around,
    Blank,
    cons: Vec<(Item, Vec<Item>)>,
    fn around(&self) -> &Around {
    fn at_home(&self, _: Item) -> bool {
    fn back_to(&self, mark: Mark) {
    fn bind(&mut self, text: &'static str) -> s::Var {
    fn bindings(&self, _: usize) -> Vec<(Ref, Vec<u8>)> {
    fn built_in(&self, _: &str) -> Option<u32> {
    fn constructor_named(&self, sort: Item, name: &str) -> Option<Item> {
    fn constructors(&self, sort: Item) -> &[Item] {
    fn declares(mut self, kind: s::DeclKind, opaque: bool) -> Tree {
    fn derived(&self, _: Sort) -> Option<&Derived> {
    fn felt(&self, _: Limit) {}
    fn field(&self, _: u32, _: u32) -> Option<Item> {
    fn for_a_test(&self, asked: antt_tree::looks::ForATest) -> Option<u64> {
    fn has_read(&self, _: &[(u8, u32)]) -> bool {
    fn instances_are_read(&self, _: Option<u32>) {}
    fn item(&self, it: Ref) -> &[u8] {
    fn item(&self, name: &str) -> Option<(Item, &Row)> {
    fn label(&mut self, text: &'static str) -> s::Label {
    fn late(&self, _: u32) -> Late<'_> {
    fn literals(&self, _: &str) -> Option<Sort> {
    fn lower(&self, own: &'static str) -> Lower<'_> {
    fn mark(&self) -> Mark {
    fn name(&mut self, text: &'static str) -> Name {
    fn name_of(&self, it: Ref) -> &str {
    fn name_taken(&self, whole: &str) -> bool {
    fn new_item(&self, _: Table, whole: &str) -> (u32, u128) {
    fn pattern(&mut self, t: &T) -> s::ArgPat {
    fn prim(&self) -> Option<Prim> {
    fn put(&self, part: &Part) -> Answer {
    fn row(&self, g: Item) -> &Row {
    fn row_of(&self, it: Kernel) -> Option<Item> {
    fn stands_by_its_signature(&self, _: u32) -> bool {
    fn term(&mut self, t: &T) -> TmId {
    Here(Box<T>),
    Hole,
    judge: Judge,
    Lam(&'static str, Box<T>),
    N(&'static str),
    names: [OnceCell<String>; IDS],
    names: Vec<&'static str>,
    next: Cell<u32>,
    own: &'static str,
    parts: [OnceCell<Vec<u8>>; IDS],
    Pi(Vec<(&'static str, T)>, Box<T>),
    pub fn add_row(&mut self, name: &str, kind: rows::Kind, kernel: Kernel) -> &mut Row {
    pub fn data(&self, name: &'static str, cons: &[(&'static str, T)]) -> Tree {
    pub fn function(&self, name: &'static str, ty: &T, clauses: &[(&[T], T)]) -> Tree {
    pub fn keep(&mut self, names: &[&str], made: Made) {
    pub fn new() -> World {
    pub fn run(&self, tree: &Tree, tactics: &dyn Tactics) -> (Made, Vec<String>) {
    pub mode: Mode,
    pub opaque: bool,
    pub session: Session,
    rows: &'a [Row],
    rows: Vec<Row>,
    scope: Vec<(&'static str, s::Var)>,
    T::App(head, args.into())
    T::Here(t.into())
    T::Lam(vars, body.into())
    T::Pi(binders.into(), end.into())
    tree: Tree,
    Type,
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
    }
    }
    }
    }
#[derive(Clone)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A host in small: it lowers terms to trees, keeps rows, and puts parts to the kernel.
/// Ids lie below this, so that each is one byte of the wire.
const IDS: usize = 128;
impl Looks for World {
impl Lower<'_> {
impl World {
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
