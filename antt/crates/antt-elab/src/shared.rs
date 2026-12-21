// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `antt nf --shared`: the normal form of a definition whose value is closed first-order data, printed
//! as a module of definitions that keeps the sharing the value has in the task's memory.
//!
//! `antt nf` prints a tree. A value that a computation built can be small as a graph and beyond
//! printing as a tree: 53,603 nodes against 6 × 10⁸³ in the case that this was made for
//! (`docs/slow-checks/4-long-run.md`). Here the VALUE is walked, not its read-back. One
//! constructor's value in memory is one node, however many places hold it, and a node that is used
//! often enough gets a definition of its own. A definition needs a signature, so the walk carries
//! each value's type along, and a type is a node like any other: a sort over its arguments.
//!
//! The walk is over the elaborator's values, which are not trusted: before anything is printed, the kernel
//! confirms that the definition equals the graph, taken as a term. The text is written from that graph. To
//! learn that the text is the value too, prove it: `refl` between the printed name and the original.
//!
//! The text is written for a new module beside the checked file: its `use` lines name each module as such a module can write it.

#![allow(
    clippy::disallowed_methods,
    clippy::disallowed_fields,
    reason = "everything here is read after the check has ended, never inside a group's elaboration"
)]

use crate::ast::ImplicitBinder;
use crate::elab::KernelRef;
use crate::hash::Map;
use crate::session::Checked;
use crate::values::read::Reader;
use antt_terms::level::Level;
use antt_terms::syntax::{ConRef, DataId, SortRef, Terms, Tm, TmId};
use antt_values::{ConId, Kind, Lenv, Machine, Run, Val, View};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

/// A node that is used more than once gets a definition if that saves this many written nodes:
/// (uses − 1) × (its written size − 1). Below that a name with its signature costs more than it saves.
const WORTH_A_NAME: u64 = 16;
/// A node whose written size passes this gets a definition though it is used once: a definition's
/// body is one kernel task, and the reader follows its nesting on the stack.
const LARGEST_BODY: u64 = 2_000;
/// The whole text has at most this many written nodes (a whole number of millions: the refusal says so).
const LARGEST_TEXT: u64 = 5_000_000;

#[derive(Clone, PartialEq, Eq, Hash)]
enum Node {
    /// a constructor over its fields
    Con(ConRef, Box<[u32]>),
    /// a data type: a sort, its level arguments, its parameters and indices
    Sort(SortRef, Box<[Level]>, Box<[u32]>),
    /// a native literal, as its read-back
    Lit(TmId),
}

impl Node {
    fn kids(&self) -> &[u32] {
        match self {
            Node::Con(_, kids) | Node::Sort(_, _, kids) => kids,
            Node::Lit(_) => &[],
        }
    }
}

/// In [`Walk::ty`]: no use of the node has been seen yet.
const UNSEEN: u32 = u32::MAX;
/// In [`Walk::ty`]: the node has no one type that can be written, so it gets no definition. It was met
/// at two types (`nil`), or at a type that [`Walk::sort`] cannot write.
const UNTYPED: u32 = u32::MAX - 1;

/// A walk over closed values and their types. Children come before parents, and equal nodes are one.
struct Walk<'w, 'a, 'h> {
    r: &'w mut Reader<'a, 'h>,
    /// the symbols under which all is read
    under: Lenv,
    nodes: Vec<Node>,
    same: Map<Node, u32>,
    /// for each node that is a value: the node of its type, or [`UNSEEN`] or [`UNTYPED`]
    ty: Vec<u32>,
    /// the node of a constructor's value, and of a data type ([`UNTYPED`]: it cannot be written)
    met: Map<Val, u32>,
}

/// A constructor whose fields are being walked.
struct Open<'h> {
    value: Val,
    con: ConRef,
    args: Run<'h>,
    kids: Vec<u32>,
    /// its type's node, or [`UNTYPED`]
    ty: u32,
    /// its data type, if the types of its fields can be told
    of: Option<Val>,
}

impl<'h> Walk<'_, '_, 'h> {
    /// The node for `n`, made if there is none. What the walk holds is counted against the task's
    /// memory.
    fn node(&mut self, n: Node) -> u32 {
        if let Some(&k) = self.same.get(&n) {
            return k;
        }
        // the node twice (the list, the key), its children twice, its type, the map's slot
        let size = size_of::<Node>() + 4 * n.kids().len();
        self.r.m.holds_beside(2 * size + 4 + 16);
        let k = u32::try_from(self.nodes.len())
            .ok()
            .filter(|&k| k < UNTYPED);
        let k = k.expect("2³² nodes are more than any memory limit lets a task hold");
        self.nodes.push(n.clone());
        self.ty.push(UNSEEN);
        self.same.insert(n, k);
        k
    }

    /// The value `k` is used at the type `ty`.
    fn used_at(&mut self, k: u32, ty: u32) {
        let known = &mut self.ty[k as usize];
        *known = if *known == UNSEEN || *known == ty {
            ty
        } else {
            UNTYPED
        };
    }

    /// The sort of `con`'s values, if their type is that sort's name alone.
    fn plain_sort(&self, con: ConRef) -> Option<SortRef> {
        let d = (self.r.g.data(con.data)).expect("a value's constructor is declared");
        let (data, sort) = (con.data, d.cons[con.con as usize].sort);
        let indices = d.sorts[sort as usize].nindices;
        (d.params.is_empty() && d.level_params == 0 && indices == 0)
            .then_some(SortRef { data, sort })
    }

    /// The node of the type of a value made by `con` that stands where a `ty` is wanted.
    fn type_of(&mut self, con: ConRef, ty: Option<Val>) -> u32 {
        match self.plain_sort(con) {
            Some(sort) => self.node(Node::Sort(sort, [].into(), [].into())),
            None => ty.map_or(UNTYPED, |ty| self.sort(ty)),
        }
    }

    /// The data type under whose parameters the fields of `c` have their types.
    fn data_type(&mut self, c: ConId, ty: Option<Val>) -> Option<Val> {
        let (data, con) = (self.r.m.con_place(c).0, self.r.con(c));
        if let Some(plain) = self.plain_sort(con) {
            return Some(self.r.m.data_value(data, plain.sort, self.under, &[]));
        }
        let ty = self.r.m.force(ty?);
        matches!(self.r.m.view(ty), View::Data(of, ..) if of == data).then_some(ty)
    }

    /// The node of the type `ty`, or [`UNTYPED`] unless it is a data type whose arguments are data types
    /// and first-order data. Calls itself as deep as types stand inside types, so it probes the stack.
    fn sort(&mut self, ty: Val) -> u32 {
        self.r.m.meter.probe();
        let ty = self.r.m.force(ty);
        if let Some(&k) = self.met.get(&ty) {
            return k;
        }
        let k = self.sort_anew(ty).unwrap_or(UNTYPED);
        self.r.m.holds_beside(16);
        self.met.insert(ty, k);
        k
    }

    fn sort_anew(&mut self, ty: Val) -> Option<u32> {
        let View::Data(data, sort, lv, args) = self.r.m.view(ty) else {
            return None;
        };
        let data = DataId(self.r.m.outer_id(data.0).1);
        let (levels, ts) = (self.r.m.terms.levels(lv.levels()).iter(), self.r.ts);
        let levels = levels.map(|&l| ts.get_level(self.r.level(l))).collect();
        // each argument at its type, read along the sort's own type, `(ps : Γ) → (δ : Δ) → Type ℓ`
        let (mut rest, mut kids) = (self.r.m.function(ty).0, Vec::with_capacity(args.len()));
        for x in args.iter() {
            let (pi, it) = (self.r.m.force(rest), self.r.m.force(x));
            kids.push(match self.r.m.view(it) {
                View::Data(..) => Some(self.sort(it)).filter(|&k| k != UNTYPED)?,
                _ => {
                    let dom = self.r.m.pi_dom(pi);
                    self.value(it, Some(dom)).ok()?
                }
            });
            rest = self.r.m.pi_cod(pi, x);
        }
        let sort = SortRef { data, sort };
        Some(self.node(Node::Sort(sort, levels, kids.into())))
    }

    /// The node of the value `root`, which stands where a `root_ty` is wanted. It keeps a stack of its
    /// own, so a deep value costs memory and not the thread's stack. `Err`: what was met that is
    /// neither a constructor's value nor a literal.
    fn value(&mut self, root: Val, root_ty: Option<Val>) -> Result<u32, &'static str> {
        let mut stack: Vec<Open<'h>> = Vec::new();
        let (mut next, mut next_ty) = (root, root_ty);
        loop {
            self.r.m.meter.tick_steps(1);
            // `next` is a finished node, or a constructor to go into
            let value = self.r.datum(next).ok_or(STUCK)?;
            let mut done = match self.r.m.view(value) {
                View::Con(c, args) => {
                    let con = self.r.con(c);
                    let ty = self.type_of(con, next_ty);
                    match self.met.get(&value) {
                        Some(&k) => {
                            self.used_at(k, ty);
                            Some(k)
                        }
                        None => {
                            (self.r.m).holds_beside(size_of::<Open<'h>>() + 4 * args.len());
                            stack.push(Open {
                                value,
                                con,
                                args,
                                kids: Vec::with_capacity(args.len()),
                                ty,
                                of: self.data_type(c, next_ty),
                            });
                            None
                        }
                    }
                }
                _ if Machine::is_literal(value) => {
                    let t = self.r.literal(value);
                    Some(self.node(Node::Lit(t)))
                }
                _ => return Err(what_it_is(self.r.m, value)),
            };
            // a finished node goes to the constructor that waits for it; one that has all its
            // fields is finished in its turn
            loop {
                let Some(top) = stack.last_mut() else {
                    return Ok(done.expect("the stack is empty only once the root is finished"));
                };
                top.kids.extend(done.take());
                let (k, args) = (top.kids.len(), top.args);
                if k < args.len() {
                    let earlier = |_: &mut Machine<'h>, j| args.get(j);
                    next = args.get(k);
                    next_ty = (top.of).map(|of| self.r.m.entry_type(of, top.con.con, k, earlier));
                    break;
                }
                let open = stack.pop().expect("it was just looked at");
                let k = self.node(Node::Con(open.con, open.kids.into()));
                self.used_at(k, open.ty);
                self.r.m.holds_beside(16);
                self.met.insert(open.value, k);
                done = Some(k);
            }
        }
    }
}

/// The graph as a term: the node `root`, at the type `ty`.
fn term_of(ts: &Terms, nodes: &[Node], root: usize, ty: u32) -> TmId {
    let mut made = Vec::with_capacity(nodes.len());
    for node in nodes {
        let kids = Vec::from_iter(node.kids().iter().map(|&k| made[k as usize]));
        made.push(match node {
            Node::Con(con, _) => ts.add(Tm::Con(*con, ts.args(&kids))),
            Node::Sort(sort, levels, _) => {
                let levels = Vec::from_iter(levels.iter().map(|it| ts.level(it.clone())));
                let head = ts.add(Tm::DataTy(*sort, ts.level_args(&levels)));
                (kids.into_iter()).fold(head, |f, x| ts.add(Tm::App(f, x)))
            }
            Node::Lit(t) => *t,
        });
    }
    ts.add(Tm::The(made[ty as usize], made[root]))
}

const STUCK: &str = "a stuck term (it rests on a definition without a body)";

/// For the refusal: what a value is that is no first-order data.
fn what_it_is(m: &Machine<'_>, v: Val) -> &'static str {
    const SHORT: &str = "a type, or a constructor or eliminator short of arguments";
    match m.view(v) {
        _ if v.neutral() => STUCK,
        View::Data(..) | View::Record(..) => SHORT,
        View::Function if m.has_lenv(v) && m.kind(v) != Kind::Line => SHORT,
        View::Lam(..) | View::Function | View::ExtLam(_) => "a function or a path",
        View::Rec(..) => "a record's value",
        View::PathCon(..) | View::Cube(Kind::FHCom | Kind::FCoe | Kind::HComType) => {
            "a path constructor, or a composite or a coercion in a higher or indexed type"
        }
        _ => "a type, or a cubical form",
    }
}

/// What [`Checked::normal_form_shared`] answers.
pub struct Shared {
    /// the module's text
    pub text: String,
    /// how many constructors and literals the value has as a graph, equal ones counted once
    pub nodes: usize,
    /// how many definitions the text has, the root's among them
    pub definitions: usize,
}

/// Why [`Checked::normal_form_shared`] has no text.
pub enum NotShared {
    /// no admitted definition has the name
    Unknown,
    /// computing or printing met a limit, or the kernel did not confirm the value, as for [`Checked::normal_form`]
    Kernel(antt_text::refusal::Refusal),
    /// the value, or where it is declared, is outside what this command prints: the reason, a clause
    /// to stand after a colon
    Refused(String),
}

/// The module that declares the kernel name `full`, and the bare name: a built-in module, or the
/// longest of `modules` that the name begins with. `children`: as for [`crate::session::builtin_module_of`].
fn home<'a>(modules: &[&'a str], children: &[&str], full: &'a str) -> Option<(&'a str, &'a str)> {
    let cut = |m: usize| (full.len() > m + 1).then(|| (&full[..m], &full[m + 1..]));
    if full.starts_with(crate::session::NATIVE_MODULE_PREFIX) {
        return cut(crate::session::builtin_module_of(full, children)?.len());
    }
    for prefix in ["Prim.Axiom.", "Prim.Derive.", "Prim."] {
        if full.starts_with(prefix) {
            return cut(prefix.len() - 1);
        }
    }
    (antt_text::show::may_be_its_module(full).find(|m| modules.contains(m)))
        .and_then(|m| cut(m.len()))
}

/// The names that the text uses: how each is written, and the imports that they need.
struct Names<'s> {
    checked: &'s Checked,
    /// what lies around a new module beside the checked file, for which the text is written: one that does not import the file, and one that does
    around: Option<[crate::elab::around::Around; 2]>,
    /// the checked file's own text
    src: &'s str,
    stack: antt_terms::StackBudget,
    /// every module that the session holds, the file's own among them
    modules: Vec<&'s str>,
    /// how often a bare name is declared in all that the session holds, by itself or as a part of an operator's name. What a core text declares is left out, and always written qualified.
    declared: Map<&'s str, u32>,
    /// what a module exports, read off its parse tree ([`crate::exports`])
    exports: BTreeMap<&'s str, BTreeSet<String>>,
    /// by module, as a module beside the file can write it ([`Self::module_written`]): the bare names that a `use` line brings in from it
    imports: BTreeMap<String, BTreeSet<&'s str>>,
    /// by module, likewise: the name under which a `use` line brings the module itself in, where a name of it is written
    /// qualified
    qualifiers: BTreeMap<String, String>,
}

impl<'s> Names<'s> {
    /// The kernel name `full` as the text writes it: bare, if nothing else that the session holds is
    /// declared by that name; else qualified by the name under which the text brings its module in.
    fn write(&mut self, full: &'s str) -> Result<String, NotShared> {
        let shown = crate::names::shown(full);
        let Some((m, bare)) = home(&self.modules, &self.checked.table.native_children, full) else {
            return Err(NotShared::Refused(format!(
                "`{shown}` is declared in no module, so no text could name it"
            )));
        };
        // (the prelude is open in every file, and its names are written in full)
        if m == "Prim" {
            return Ok(shown.into_owned());
        }
        // (a block that is not `pub` may have its names passed on)
        let own = antt_text::names::bare(bare);
        let passed_on = own != bare && self.out_of_reach(full).is_some();
        if !crate::session::is_builtin_module(m) && !passed_on && !self.exported(m).contains(bare) {
            return Err(NotShared::Refused(match own == bare {
                true => format!(
                    "`{shown}` is private to its module (it is not marked `pub`), so no text outside could name it"
                ),
                false => format!(
                    "`{shown}`, or a block around it, is not marked `pub`. If a block of this file passes it on, ask from a file that imports this one"
                ),
            }));
        }
        let (m, bare) = (&full[..full.len() - own.len() - 1], own);
        let (m, there) = self.module_written(full, m, bare)?;
        // (an `as` name is written behind its module's qualifier: whether it is free in the text is not looked into)
        let counted = !full.starts_with(crate::report::ARITH);
        if counted && there == bare && self.declared.get(bare) == Some(&1) {
            self.imports.entry(m).or_default().insert(bare);
            return Ok(crate::names::written(bare).into_owned());
        }
        // the module's last segment, primed until it is no other module's here and no declared name
        if !self.qualifiers.contains_key(&m) {
            let mut q = m.rsplit('.').next().unwrap_or(&m).to_string();
            while self.qualifiers.values().any(|other| *other == q)
                || self.declared.contains_key(q.as_str())
            {
                q.push('\'');
            }
            self.qualifiers.insert(m.clone(), q);
        }
        Ok(crate::names::shown(&format!("{}.{there}", self.qualifiers[&m])).into_owned())
    }

    /// The constructor number `con` of `data`: by its own name ([`Self::write`]). Or, where the text has no way to write that, behind its data type, `N.s`, which is read
    /// wherever the type is.
    fn write_constructor(
        &mut self,
        data: &'s antt_terms::data::DataDecl,
        con: u32,
    ) -> Result<String, NotShared> {
        let con = &data.cons[con as usize];
        let bare = con.name.rsplit('.').next().unwrap_or(&con.name);
        if !(self.out_of_reach(&con.name)).is_some_and(|it| it.is_out_of_reach()) {
            return self.write(&con.name);
        }
        let ty = self.write(&data.sorts[con.sort as usize].name)?;
        Ok(format!("{ty}.{}", crate::names::written(bare)))
    }

    /// How the item `full` is written in a new module beside the checked file, if no path leads from there to its module ([`crate::elab::around::Around::way_to`]).
    /// The text is for such a module, and not for the file itself, which also sees what is private to it: its own `mod` lines that are not `pub`.
    /// What the file itself passes on is taken only where there is no other way: a text that imports the file is read only if all of the file is admitted.
    fn out_of_reach(&self, full: &str) -> Option<antt_text::show::Spelling> {
        let [without_the_file, importing_it] = self.around.as_ref()?;
        let full = &*self.checked.table.as_asked(&self.checked.globals, full);
        match without_the_file.way_to(full) {
            Some(antt_text::show::Spelling::OutOfReach(_)) => importing_it.way_to(full),
            way => way,
        }
    }

    /// How such a module writes the module that a `use` line takes the item `full` from: `m`, if a path leads there. Else a module that passes the item on, or the text of
    /// `m` through one that passes `m` on, `lib.Open.K` for `lib.Hid.K`. With it, the item's name there: `bare`, its name in `m`, or the `as` name under
    /// which that module passes it on. Refused where antt finds no such module.
    fn module_written(
        &self,
        full: &str,
