// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A scoped group as the core's tree ([`antt_tree::syntax`]).

use crate::ast::{self as a, Ast, BinderId, GlobalId, Head, TmRef};
use crate::hash::{Map, TextMap};
use crate::scope::{self as s, ClauseLhs, Scoped, ScopedKind, Toks};
use crate::span::Span;
use crate::token::{Rw, TokIx, TokKind};
use antt_terms::StackBudget;
use antt_text::show;
use antt_tree::syntax::*;
use std::borrow::Cow;

/// From the tree's handles to what they were made of.
#[derive(Default)]
pub(crate) struct Back<'a> {
    /// by term: its arena's number and its node
    pub nodes: Vec<(u32, TmRef)>,
    /// by variable: its binder's token
    pub vars: Vec<TokIx>,
    /// the tokens of labels, and of `_` in patterns
    pub labels: Vec<TokIx>,
    /// by declaration
    pub decls: Vec<&'a Scoped>,
    /// by the number in [`Tm::Refused`]
    pub refused: Vec<&'a s::ScopeError>,
}

impl<'a> Back<'a> {
    /// The same of `copy`, which has the declarations of `group` in their places.
    pub(crate) fn of_the_copy(&self, group: &'a Scoped, copy: &'a Scoped) -> Back<'a> {
        let inner = |g: &'a Scoped| match &g.kind {
            ScopedKind::Mutual(members) => Vec::from_iter(members),
            ScopedKind::Function { clauses, .. } => {
                clauses.iter().flat_map(|c| &c.where_).collect()
            }
            _ => Vec::new(),
        };
        let (mut todo, mut decls) = (vec![(group, copy)], self.decls.clone());
        while let Some((one, other)) = todo.pop().filter(|_| !std::ptr::eq(group, copy)) {
            let its = decls.iter_mut().filter(|it| std::ptr::eq(**it, one));
            its.for_each(|it| *it = other);
            todo.extend(inner(one).into_iter().zip(inner(other)));
        }
        Back {
            nodes: self.nodes.clone(),
            vars: self.vars.clone(),
            decls,
            refused: self.refused.clone(),
            labels: self.labels.clone(),
        }
    }
}

#[derive(Debug)]
pub(crate) enum NoTree {
    TooDeep(Span),
    /// a name of the group where no member is meant
    NoMember(Span),
    Malformed(&'static str),
}

impl NoTree {
    /// As the refusal of the group whose name stands at `name`.
    pub(crate) fn refusal(self, name: Place) -> antt_tree::Finding {
        use antt_tree::finding::{Internal, KernelRejected, Limit, Stopped, Thing, Unsupported};
        match self {
            NoTree::TooDeep(at) => {
                let stopped = Stopped {
                    at: Some(place(at)),
                    ..Stopped::default()
                };
                let (met, stopped) = (Limit::Stack, Box::new(stopped));
                KernelRejected::ElaborationMetALimit { met, stopped }.at(name)
            }
            NoTree::NoMember(at) => {
                let member = Thing::Written(place(at));
                Unsupported::RefersToItsOwnDeclarationGroup { member }.at(place(at))
            }
            NoTree::Malformed(what) => {
                Internal::ElaborationStoppedOnAnInternalCheck { what, at: None }.at(name)
            }
        }
    }
}

type R<T> = Result<T, NoTree>;

/// The arena's own mark on a node that antt made for no text; the tree does not keep it.
pub(crate) const MADE: u8 = 128;

/// The constructor at `t` takes nothing of its blocks: it is written by its whole path, or built in a front end's group (`built`), be it by a plug-in in an author's
/// text. `marks`: the arena's, with [`MADE`].
pub(crate) fn is_apart_from_its_blocks((ast, marks): (&Ast, &[u8]), t: TmRef, built: bool) -> bool {
    let mark = Marks(marks.get(t.0 as usize).copied().unwrap_or(0));
    let by_a_plugin = mark.has(Marks::UNWRITTEN) && !mark.has(MADE | Marks::BROUGHT);
    let read = mark.has(Marks::GUEST | Marks::BROUGHT);
    built && (by_a_plugin || !read) || ast.is_meant_from_outside(t)
}

#[derive(Copy, Clone)]
enum Member {
    Decl(DeclId),
    Con(DeclId, u32),
}

/// So many names and variables are found by going through them.
const FEW: usize = 16;

struct Lowering<'a, 't> {
    tk: Toks<'a>,
    stack: StackBudget,
    tree: &'t mut Tree,
    back: Back<'a>,
    /// the names after the first [`FEW`]
    names: TextMap<Cow<'a, str>, Name>,
    /// in the order of the tokens
    members: Vec<(TokIx, Member)>,
    /// the slot at which each binder was bound last, if that is not among the first [`FEW`]
    bound: Map<BinderId, u32>,
    /// the variables in scope, by slot
    scope: Vec<(BinderId, Var)>,
    /// the applications whose arguments are still to come, the next last
    links: Vec<TmRef>,
    ast: &'a Ast,
    marks: Vec<u8>,
    /// by a front end: the constructors that it builds take nothing of the blocks
    built: bool,
    /// the next declaration to be completed
    next: usize,
}

/// Writes over `tree`, as far as it comes.
pub(crate) fn lower<'a>(
    tk: Toks<'a>,
    group: &'a Scoped,
    stack: StackBudget,
    tree: &mut Tree,
) -> (Back<'a>, R<()>) {
    let mut it = Lowering::new(tk, &group.ast, stack, tree);
    it.built = tk.tokens().minted;
    let done = it.group(group);
    (it.back, done)
}

/// `ty` as the type of the root, beneath the variables `around`, which are the tree's first; the first `slots` are the blocks'.
pub(crate) fn lower_a_type(
    (tk, ast, ty): (Toks<'_>, &Ast, TmRef),
    (around, slots): (&[BinderId], u32),
    (levels, bounds): (&[std::sync::Arc<str>], &antt_text::copy::LevelBounds),
    stack: StackBudget,
) -> R<Tree> {
    let mut tree = Tree::default();
    let mut it = Lowering::new(tk, ast, stack, &mut tree);
    it.enter(ast);
    let (name, at, origin) = (it.name("_"), Place::default(), Origin::Generated);
    for (&id, slot) in around.iter().zip(0..) {
        let instance = (ast.instances()).is_some_and(|it| it.binders.contains(&id));
        it.bound_as(
            id,
            VarInfo {
                name,
                at,
                slot,
                origin,
                instance,
            },
        );
    }
    it.instances()?;
    let label = |it: &mut Lowering<'_, '_>, l: &std::sync::Arc<str>| {
        let name = it.name(l.to_string());
        Ok(Label { name, at })
    };
    let root = Decl {
        name: Label { name, at },
        origin,
        kind: DeclKind::Function {
            ty: it.tm(ty)?,
            clauses: List::EMPTY,
        },
        private: true,
        sealing: Sealing::default(),
        levels: it.list(levels, label)?,
        bounds: it.list(bounds, |s, (p, l)| {
            Ok((p.0, s.level(&a::Level::of_the_kernels(l))?))
        })?,
        slots,
    };
    it.tree.add_decl(root);
    Ok(tree)
}

/// A list that is written while other lists are: its room is taken when its first item comes.
struct Growing<T> {
    most: usize,
    room: List<T>,
    len: usize,
}

impl<T: Listed + Copy> Growing<T> {
    fn of(most: usize) -> Growing<T> {
        let (room, len) = (List::EMPTY, 0);
        Growing { most, room, len }
    }

    fn push(&mut self, tree: &mut Tree, it: T) {
        match self.len {
            0 => self.room = tree.add_room(self.most, it),
            k => tree.set(self.room, k, it),
        }
        self.len += 1;
    }

    fn done(self) -> List<T> {
        self.room.take(self.len)
    }
}

pub(crate) fn place(at: Span) -> Place {
    Place {
        start: at.start,
        end: at.end,
    }
}

fn item(g: GlobalId) -> Item {
    Item(g.0)
}

impl<'a, 't> Lowering<'a, 't> {
    fn new(tk: Toks<'a>, ast: &'a Ast, stack: StackBudget, tree: &'t mut Tree) -> Self {
        tree.clear();
        Lowering {
            tk,
            stack,
            tree,
            back: Back {
                nodes: Vec::with_capacity(ast.len() + FEW),
                vars: Vec::with_capacity(FEW),
                ..Back::default()
            },
            names: TextMap::default(),
            members: Vec::new(),
            bound: Map::default(),
            scope: Vec::with_capacity(FEW),
            links: Vec::with_capacity(FEW),
            ast,
            marks: Vec::new(),
            built: false,
            next: 0,
        }
    }

    fn group(&mut self, group: &'a Scoped) -> R<()> {
        self.declare(group);
        let first = match &group.kind {
            ScopedKind::Mutual(members) => members.first().unwrap_or(group),
            _ => group,
        };
        self.enter(&first.ast);
        // (number 0: `Looks::refusal_for_a_form`)
        (self.back.refused).extend(first.ast.refused_for_a_form().map(|it| &it.0));
        let blocks = &first.modules[..first.modules.len() * usize::from(!first.sealing.bundle)];
        self.tree.blocks = self.list(blocks, |it, (id, params, levels)| {
            let (id, params, levels) = (id.0, it.binders(params)?, *levels);
            Ok(Block { id, params, levels })
        })?;
        self.instances()?;
        self.decl(group).map(drop)
    }

    fn instances(&mut self) -> R<()> {
        if let Some(all) = self.ast.instances() {
            self.tree.instances = Some(Instances {
                above_blocks: self.list(&all.above_blocks, Lowering::in_scope)?,
                here: self.in_scope(&all.here)?,
                public: all.public,
            });
        }
        Ok(())
    }

    fn list<'x, X, T: Listed + Copy>(
        &mut self,
        all: &'x [X],
        mut one: impl FnMut(&mut Self, &'x X) -> R<T>,
    ) -> R<List<T>> {
        let mut list = Growing::of(all.len());
        for x in all {
            let it = one(self, x)?;
            list.push(self.tree, it);
        }
        Ok(list.done())
    }

    /// Numbers the declarations in the order in which [`Self::decl`] comes to them.
    fn declare(&mut self, group: &'a Scoped) {
        let mut todo = vec![group];
        while let Some(g) = todo.pop() {
            let d = DeclId::new(self.back.decls.len());
            let first_name = |mut g: &Scoped| loop {
                g = match &g.kind {
                    ScopedKind::Function { name, .. } | ScopedKind::Ruleset { name, .. } => {
                        return Some(*name);
                    }
                    ScopedKind::Data(it) => return Some(it.name),
                    ScopedKind::Record(it) => return Some(it.name),
                    ScopedKind::Open { names, defines, .. } => {
                        return defines.or(names.first().map(|it| it.name));
                    }
                    ScopedKind::Mutual(members) => members.first()?,
                }
            };
            let name = first_name(g);
            let declares = match &g.kind {
                ScopedKind::Mutual(_) => false,
                ScopedKind::Open { defines, .. } => defines.is_some(),
                _ => true,
            };
            if let Some(name) = name.filter(|_| declares) {
                self.members.push((name, Member::Decl(d)));
            }
            if let ScopedKind::Data(data) = &g.kind {
                for (c, k) in data.cons.iter().flat_map(|c| &c.names).zip(0..) {
                    self.members.push((*c, Member::Con(d, k)));
                }
            }
            let label = match name {
                Some(name) => self.label(name),
                None => Label {
                    name: self.name("_"),
                    at: Place::default(),
                },
            };
            self.tree.add_decl(Decl {
                name: label,
                origin: name.map_or(Origin::Blank, |it| self.origin(it)),
                kind: DeclKind::Mutual(List::EMPTY),
                private: g.private,
                sealing: Sealing::default(),
                levels: List::EMPTY,
                bounds: List::EMPTY,
                slots: 0,
            });
            self.back.decls.push(g);
            todo.extend(g.below().rev());
        }
        self.members.sort_by_key(|it| it.0);
    }

    /// The first that the token declares.
    fn member(&self, t: TokIx) -> Option<Member> {
        let at = self.members.partition_point(|it| it.0 < t);
        (self.members.get(at)).and_then(|it| (it.0 == t).then_some(it.1))
    }

    fn enter(&mut self, ast: &'a Ast) -> (&'a Ast, Vec<u8>) {
        let marks = std::mem::replace(&mut self.marks, ast.marks(MADE));
        (std::mem::replace(&mut self.ast, ast), marks)
    }

    fn descend(&self, at: Span) -> R<()> {
        match self.stack.exhausted() {
            true => Err(NoTree::TooDeep(at)),
            false => Ok(()),
        }
    }

    fn name(&mut self, text: impl Into<Cow<'a, str>>) -> Name {
        let text = text.into();
        let mut first = (0..self.tree.names().min(FEW)).map(Name::new);
        match first.find(|it| self.tree.name(*it) == text) {
            Some(it) => it,
            None if self.tree.names() < FEW => self.tree.add_name(&text),
            None if let Some(it) = self.names.get(&*text) => *it,
            None => {
                let it = self.tree.add_name(&text);
                self.names.insert(text, it);
                it
            }
        }
    }

    fn label(&mut self, t: TokIx) -> Label {
        self.back.labels.push(t);
        Label {
            name: self.name(self.tk.text(t)),
            at: place(self.tk.span(t)),
        }
    }

    /// (antt's own token of a projection holds the dot)
    fn field(&mut self, t: TokIx) -> Label {
        self.back.labels.push(t);
        Label {
            name: self.name(self.tk.text(t).trim_start_matches('.')),
            at: place(self.tk.span(t)),
        }
    }

    /// A label, or in an update a path of them, each number in plain decimal.
    fn way(&mut self, t: TokIx) -> Label {
        if self.tk.tokens().kind(t) != TokKind::QName {
            return self.label(t);
        }
        self.back.labels.push(t);
        let one = |it: crate::token::Segment<'a>| match it.kind {
            TokKind::Numeral(k) => k.to_string().into(),
            _ => it.text,
        };
        let all = Vec::from_iter(crate::token::segments(self.tk.src(), self.tk.span(t)).map(one));
        Label {
            name: self.name(all.join(".")),
            at: place(self.tk.span(t)),
        }
    }

    fn labels(&mut self, all: &[TokIx], fields: bool) -> List<Label> {
        let mut list = Growing::of(all.len());
        for t in all {
            let it = if fields {
                self.field(*t)
            } else {
                self.label(*t)
            };
            list.push(self.tree, it);
        }
        list.done()
    }

    fn arg_label(&mut self, it: a::ArgLabel) -> ArgLabel {
        ArgLabel {
            label: self.label(it.tok),
            instance: it.instance,
        }
    }

    fn origin(&self, t: TokIx) -> Origin {
        let tokens = self.tk.tokens();
        match tokens.generated(t) {
            _ if t.is_inserted() => Origin::Inserted,
            _ if tokens.kind(t) == TokKind::Rw(Rw::Underscore) => Origin::Blank,
            Some((_, g)) if g.given => Origin::Given,
            Some(_) => Origin::Generated,
            None => Origin::Written,
        }
    }

    fn bind(&mut self, t: TokIx, instance: bool) -> Var {
        let (Label { name, at }, origin) = (self.label(t), self.origin(t));
        self.back.vars.push(t);
        let id = match origin {
            Origin::Blank => BinderId::NONE,
            _ => self.tk.binder_id(t),
        };
        let (slot, instance) = (
            self.scope.len() as u32,
            instance || origin == Origin::Inserted,
        );
        self.bound_as(
            id,
            VarInfo {
                name,
                at,
                slot,
                origin,
                instance,
            },
        )
    }

    fn bound_as(&mut self, id: BinderId, it: VarInfo) -> Var {
        let var = self.tree.add_var(it);
        if self.scope.len() >= FEW {
            self.bound.insert(id, self.scope.len() as u32);
        }
        self.scope.push((id, var));
        var
    }

    fn bound_since(&mut self, from: usize) -> List<Var> {
        self.tree.add_list(self.scope[from..].iter().map(|it| it.1))
    }

    fn var(&self, id: BinderId) -> R<Var> {
        let later = || self.scope.get(*self.bound.get(&id)? as usize);
        let found = (self.scope.iter().take(FEW).find(|it| it.0 == id)).or_else(later);
        let found = found.filter(|it| it.0 == id && id != BinderId::NONE);
        (found.map(|it| it.1)).ok_or(NoTree::Malformed(
            "the text names a variable that is not in scope",
        ))
    }

    fn items(&mut self, all: &[GlobalId]) -> List<Item> {
        self.tree.add_list(all.iter().map(|g| item(*g)))
    }

    fn named(&mut self, all: &[(Span, GlobalId)]) -> List<Named> {
        self.tree.add_list(all.iter().map(|(at, g)| Named {
            item: item(*g),
            at: place(*at),
        }))
    }

    fn in_scope(&mut self, it: &a::InScope) -> R<InScope> {
        // (a signature that stands alone has no `where` block)
        let gone = |t: &TmRef| matches!(self.ast.get(*t), a::Tm::Head(Head::Where(t)) if self.member(*t).is_none());
        let names = Vec::from_iter(it.names.iter().copied().filter(|t| !gone(t)));
        Ok(InScope {
            names: self.tms(&names)?,
            not_admitted: self.tms(&it.not_admitted)?,
        })
    }

    fn steps(&mut self, all: &[show::Step], (of, at): (TmRef, Span)) -> R<List<Step>> {
        let mut out = Vec::with_capacity(all.len());
        for step in all {
            out.push(match step {
                show::Step::Levels(levels) => {
                    let mut these = Vec::with_capacity(levels.len());
                    for l in levels {
                        let l = l.as_ref().map(a::Level::of_the_kernels);
                        these.push(l.map(|l| self.level(&l)).transpose()?);
                    }
                    Step::Levels(self.tree.add_list(these))
                }
                show::Step::Terms(row) => Step::Terms(Item(*row)),
                show::Step::Let(x, row) => {
                    let x = Tm::Var(self.var(BinderId::unpacked(*x))?);
                    Step::Let(self.add(x, of, at, 0), Item(*row))
                }
                show::Step::Same => Step::Same,
            });
        }
        Ok(self.tree.add_list(out))
    }

    fn passes(&mut self, it: &a::Passes, of: (TmRef, Span)) -> R<Passes> {
        if it.is_empty() {
            return Ok(Passes::default());
        }
        let steps = self.steps(it.steps(), of)?;
        let fewest = match std::ptr::eq(it.steps(), it.fewest()) {
            true => steps,
            false => self.steps(it.fewest(), of)?,
        };
        Ok(Passes { steps, fewest })
    }

    fn level(&mut self, l: &a::Level) -> R<LevelId> {
        self.descend(Span::default())?;
        let l = match l {
            a::Level::Num(n) => Level::Num(*n),
            a::Level::Param(k) => Level::Param(*k),
            a::Level::Plus(l, n) => Level::Plus(self.level(l)?, *n),
            a::Level::Max(l, r) => Level::Max(self.level(l)?, self.level(r)?),
            a::Level::Blank => Level::Blank,
        };
        Ok(self.tree.add_level(l))
    }

    fn dim(&self, r: a::Dim) -> R<Dim> {
        Ok(match r {
            a::Dim::Zero => Dim::Zero,
            a::Dim::One => Dim::One,
            a::Dim::Var(i) => Dim::Var(self.var(i)?),
        })
    }

    fn cof(&mut self, c: &a::Cof, at: Span) -> R<CofId> {
        self.descend(at)?;
        let c = match c {
            a::Cof::Eq(r, s) => Cof::Eq(self.dim(*r)?, self.dim(*s)?),
            a::Cof::And(x, y) => Cof::And(self.cof(x, at)?, self.cof(y, at)?),
            a::Cof::Or(x, y) => Cof::Or(self.cof(x, at)?, self.cof(y, at)?),
            a::Cof::Forall(i, x) => {
                let i = self.bind(*i, false);
                let x = self.cof(x, at)?;
                self.scope.pop();
                Cof::Forall(i, x)
            }
            a::Cof::Var(x) => Cof::Var(self.var(*x)?),
        };
        Ok(self.tree.add_cof(c))
    }

    fn faces(&mut self, all: &[a::Face]) -> R<List<Face>> {
        self.list(all, |s, it| {
            Ok(Face {
                cof: s.cof(&it.cof, it.cof_span)?,
                at: place(it.cof_span),
                body: s.tm(it.body)?,
            })
        })
    }

    fn line(&mut self, dim: TokIx, body: TmRef) -> R<(Var, TmId)> {
        let dim = self.bind(dim, false);
        let body = self.tm(body)?;
        self.scope.pop();
        Ok((dim, body))
    }

    fn tubes(&mut self, all: &[a::Tube]) -> R<List<Tube>> {
        self.list(all, |s, it| {
            let (cof, at) = (s.cof(&it.cof, it.cof_span)?, place(it.cof_span));
            let (dim, body) = s.line(it.dim, it.body)?;
            Ok(Tube { cof, at, dim, body })
        })
    }

    /// The variables stay in scope.
    fn binders(&mut self, all: &[a::Binder]) -> R<List<Binder>> {
        let mut out = Growing::of(all.len());
        let one_type = |x: &a::Binder, y: &a::Binder| {
            y.repeats && x.ty == y.ty && x.kind == y.kind && x.name.is_some() && y.name.is_some()
        };
        for group in all.chunk_by(one_type) {
            let kind = match group[0].kind {
                a::BinderKind::Explicit => BinderKind::Explicit,
                a::BinderKind::Implicit => BinderKind::Implicit,
                a::BinderKind::Instance => BinderKind::Instance,
                a::BinderKind::Cof => BinderKind::Cof,
            };
            let (ty, from) = (self.tm(group[0].ty)?, self.scope.len());
            for x in group.iter().filter_map(|b| b.name) {
                self.bind(x, kind == BinderKind::Instance);
