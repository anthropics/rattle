// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Concrete syntax (spec §1.2 phase 3): declarations, binders and bracketing structure, with
//! application sequences left *unresolved* — `a + b * c` is the item list `[a, +, b, *, c]`
//! until fixity resolution (§2.4), which needs the scope. Nodes live in two arenas indexed by
//! [`ExprId`] and [`DeclId`]; leaves are token indices into the laid-out [`Tokens`], so every
//! node knows its span and the formatter can find the trivia around any token. Nothing here
//! is interpreted: patterns are expressions to be reinterpreted, brace groups are classified
//! only by the punctuation inside them, and numerals are not yet levels or endpoints.

use crate::deep::{
    self,
    Piece::{Field, Tree},
};
use crate::span::Span;
use crate::token::{Rw, TokIx, TokKind, Tokens};
use std::fmt;

#[derive(Copy, Clone, PartialEq, Eq, Debug, Hash)]
pub struct ExprId(pub u32);

#[derive(Copy, Clone, PartialEq, Eq, Debug, Hash)]
pub struct DeclId(pub u32);

/// A parsed file: the arenas, and the top-level block in order.
#[derive(Clone, Debug, Default)]
pub struct Cst {
    /// private so that [`Cst::push_expr`] is the only way in: `ends` is kept in step with it
    exprs: Vec<Expr>,
    /// the first and last token of `exprs[i]`, recorded when it was pushed — every node a
    /// node refers to is pushed before it and none is changed afterward, so this is final and
    /// a span is a lookup, not a walk down the right spine of nested binders
    ends: Vec<(TokIx, TokIx)>,
    pub decls: Vec<Decl>,
    pub file: Vec<DeclId>,
    /// every [`LevelBound`] of the text, by its name, in the order of the text
    pub bounds: Vec<(TokIx, Level)>,
    /// the trees adopted since the file was parsed ([`Cst::adopt`])
    adopted: Adopted,
}

/// Trees kept beside a file's through a shared reference, for as long as it. The scope checker holds
/// the file's tree shared for as long as it runs; a term that a plug-in finds inside a raw body is
/// parsed only then, into a tree of its own, which has to live as long.
#[derive(Clone, Debug, Default)]
struct Adopted(crate::appended::Appended<Cst>);

/// Freed by a loop, whichever tree adopted which. (The scope checker has one tree adopt them all.)
impl Drop for Adopted {
    fn drop(&mut self) {
        let mut trees = self.0.take();
        while let Some(mut tree) = trees.pop() {
            trees.append(&mut tree.adopted.0.take());
        }
    }
}

impl Cst {
    /// A copy of a tree that has adopted nothing. (`clone` goes down into what was adopted, by a recursion.)
    pub(crate) fn copy_as_parsed(&self) -> Cst {
        assert_eq!(self.adopted.0.len(), 0, "it is copied before it adopts");
        Cst {
            exprs: self.exprs.clone(),
            ends: self.ends.clone(),
            decls: self.decls.clone(),
            file: self.file.clone(),
            bounds: self.bounds.clone(),
            adopted: Adopted::default(),
        }
    }

    /// Keep `tree` for as long as this one.
    pub(crate) fn adopt(&self, tree: Cst) -> &Cst {
        self.adopted.0.push(tree)
    }

    pub fn expr(&self, e: ExprId) -> &Expr {
        &self.exprs[e.0 as usize]
    }

    /// Every expression node, in the order pushed (children before parents).
    pub fn exprs(&self) -> &[Expr] {
        &self.exprs
    }

    pub fn decl(&self, d: DeclId) -> &Decl {
        &self.decls[d.0 as usize]
    }

    pub(crate) fn decl_mut(&mut self, d: DeclId) -> &mut Decl {
        &mut self.decls[d.0 as usize]
    }

    pub fn push_expr(&mut self, e: Expr) -> ExprId {
        let ends = self.ends_of(&e);
        self.exprs.push(e);
        self.ends.push(ends);
        ExprId(self.exprs.len() as u32 - 1)
    }

    pub fn push_decl(&mut self, d: Decl) -> DeclId {
        self.decls.push(d);
        DeclId(self.decls.len() as u32 - 1)
    }
}

// ----------------------------------------------------------------------------- expressions

#[derive(Clone, Debug)]
pub enum Expr {
    /// An application sequence: one or more items whose operator structure is not yet known.
    Seq(Vec<Item>),
    /// `λ b̄. e`
    Lam {
        kw: TokIx,
        binders: Vec<LamBinder>,
        dot: TokIx,
        body: ExprId,
    },
    /// `let lhs (: A)? = e₁ in e₂`
    Let {
        kw: TokIx,
        lhs: LetLhs,
        ty: Option<(TokIx, ExprId)>,
        eq: TokIx,
        val: ExprId,
        in_kw: TokIx,
        body: ExprId,
    },
    /// `unfold g h in e`
    Unfold {
        kw: TokIx,
        names: Vec<TokIx>,
        in_kw: TokIx,
        body: ExprId,
    },
    /// `do` and its block of statements: at least one, the last of them an expression
    Do(Block<Stmt>),
    /// `binder+ → e` — Π over typed, implicit and cofibration binders. An `𝕀`-only telescope
    /// whose codomain ends in a restriction is the extension type; that is decided later.
    Pi {
        binders: Vec<Binder>,
        arrow: TokIx,
        cod: ExprId,
    },
    /// `A → B` with `A` a sequence.
    Arrow {
        dom: ExprId,
        arrow: TokIx,
        cod: ExprId,
    },
}

/// One element of an application sequence.
#[derive(Clone, Debug)]
pub enum Item {
    Name(TokIx),
    QName(TokIx),
    Numeral(TokIx),
    /// `"…"`
    Text(TokIx),
    /// `_`
    Underscore(TokIx),
    /// `?` or `?name`
    Hole(TokIx),
    /// `{! e !}` or `{! !}`
    HoleFilled {
        open: TokIx,
        inner: Option<ExprId>,
        close: TokIx,
    },
    /// a use of imported syntax, `⟦ … ⟧`: the opener, the raw body, the closer (`crate::plugin`)
    Syntax {
        open: TokIx,
        body: TokIx,
        close: TokIx,
    },
    /// `.f` / `.k`, right behind a term in parentheses, a use of a plug-in's syntax or another projection: they are one atom
    Proj(TokIx),
    /// the built-in `×`
    Times(TokIx),
    /// `(x y : A) ×` — the dependent Σ binder; `times` is the `×` token
    SigmaBinder {
        binder: TypedBinder,
        times: TokIx,
    },
    /// `(e)`
    Paren {
        open: TokIx,
        inner: ExprId,
        close: TokIx,
    },
    /// `(← e)` — a nested action: `e` is run just before the statement of the `do` block that this stands in, and this is what it gives. (As the list of a
    /// tactic's call or of a `ruleset` it is one entry with the mark `←`: only the scope checker knows which names are tactics'.)
    Action {
        open: TokIx,
        arrow: TokIx,
        inner: ExprId,
        close: TokIx,
    },
    /// a `λ`, a `let` or a `do` block written without parentheses after other items: `f x λ y. e`,
    /// `m >>= λ a. e`. It reaches as far right as it can, so it is the last item of its sequence, but for a `do` block that a line further left has ended
    Tail(ExprId),
    /// `(e , … , e)`, two or more components
    Tuple {
        open: TokIx,
        elems: Vec<ExprId>,
        close: TokIx,
    },
    /// `[ e , … , e ]`, one or more elements
    List {
        open: TokIx,
        elems: Vec<ExprId>,
        close: TokIx,
    },
    /// `( φ )` — parenthesized, and its top level has `=`, or two names before a dot, as in `∀ i. φ`
    CofParen {
        open: TokIx,
        cof: Cof,
        close: TokIx,
    },
    /// `[ φ ]` — a bracket group that is neither system nor list: the type of a cofibration's proofs
    CofBrack {
        open: TokIx,
        cof: Cof,
        close: TokIx,
    },
    /// `[ φ ↦ e | … ]` — restriction after an item, a partial element standing first
    Sys(Sys),
    /// `{x = e}` or `⦃x = e⦄` — an implicit argument by name (in patterns, `{x = p}`)
    NamedArg {
        open: TokIx,
        name: TokIx,
        eq: TokIx,
        val: ExprId,
        close: TokIx,
    },
    /// `{ℓ, …}` — level arguments (in patterns, `{x}` is an implicit pun: reinterpreted)
    Levels {
        open: TokIx,
        levels: Vec<Level>,
        close: TokIx,
    },
    /// `⦃x⦄`: a pattern, `⦃x = x⦄`
    InstancePun {
        open: TokIx,
        name: TokIx,
        close: TokIx,
    },
    /// `record { f = e; … }`. With no field it is also the record type that has none: the type that is expected tells
    RecordLit {
        kw: TokIx,
        open: TokIx,
        fields: Vec<RecField>,
        close: TokIx,
    },
    /// `record r { f = e; … }`: `r` with the written fields given anew. `of` is one token, or one bracket group with its projections
    RecordUpdate {
        kw: TokIx,
        of: ExprId,
        open: TokIx,
        fields: Vec<RecField>,
        close: TokIx,
    },
    /// `record { f : A; … }`: a record type with no name, at least one field. In each field `eq` is the `:` and `val` the type
    RecTy {
        kw: TokIx,
        open: TokIx,
        fields: Vec<RecField>,
        close: TokIx,
    },
    /// `Type ℓ`
    Type {
        kw: TokIx,
        level: Level,
    },
    /// `𝕀`
    I(TokIx),
    /// `𝔽`
    F(TokIx),
    /// `coe r s (i. A) a`, and `fcoe` and `tcoe` in the same shape: `kw` is the word
    Coe {
        kw: TokIx,
        r: ExprId,
        s: ExprId,
        line: Line,
        body: ExprId,
    },
    /// `hcom r s a [tubes]`
    Hcom {
        kw: TokIx,
        r: ExprId,
        s: ExprId,
        cap: ExprId,
        tubes: Tubes,
    },
    /// `com r s (i. A) a [tubes]`
    Com {
        kw: TokIx,
        r: ExprId,
        s: ExprId,
        line: Line,
        cap: ExprId,
        tubes: Tubes,
    },
    /// `elim [cases]`, `elim e [cases]`, `elim e as P̄ [cases]`
    Elim {
        kw: TokIx,
        scrut: Option<ExprId>,
        motives: Option<(TokIx, Vec<ExprId>)>,
        cases: Cases,
    },
}

/// `(i. A)`
#[derive(Clone, Debug)]
pub struct Line {
    pub open: TokIx,
    pub name: TokIx,
    pub dot: TokIx,
    pub body: ExprId,
    pub close: TokIx,
}

#[derive(Clone, Debug)]
pub struct RecField {
    /// the label: a name, or a numeral in plain digits. In a record type it binds its field in the later fields' types
    pub name: TokIx,
    /// in a record type, `as` and the name that binds the field in the later fields' types; with none the label binds it
    pub alias: Option<(TokIx, TokIx)>,
    pub eq: TokIx,
    pub val: ExprId,
}

impl RecField {
    /// In a record type, the token that binds the field.
    pub fn binder(&self) -> TokIx {
        self.alias.map_or(self.name, |(_, name)| name)
    }
}

#[derive(Clone, Debug)]
pub struct Sys {
    pub open: TokIx,
    pub faces: Vec<Face>,
    pub close: TokIx,
}

#[derive(Clone, Debug)]
pub struct Face {
    pub cof: Cof,
    pub mapsto: TokIx,
    pub body: ExprId,
}

#[derive(Clone, Debug)]
pub struct Tubes {
    pub open: TokIx,
    pub tubes: Vec<Tube>,
    pub close: TokIx,
}

/// `φ ↦ j. u`
#[derive(Clone, Debug)]
pub struct Tube {
    pub cof: Cof,
    pub mapsto: TokIx,
    pub name: TokIx,
    pub dot: TokIx,
    pub body: ExprId,
}

#[derive(Clone, Debug)]
pub struct Cases {
    pub open: TokIx,
    pub cases: Vec<Case>,
    pub close: TokIx,
}

/// `c p̄ ↦ e` — the left side is an expression, reinterpreted as a pattern later.
#[derive(Clone, Debug)]
pub struct Case {
    pub lhs: ExprId,
    pub mapsto: TokIx,
    pub body: ExprId,
}

pub enum Cof {
    Eq(Dim, TokIx, Dim),
    /// `φ ∧ ψ` or `φ ∨ ψ`, nested to the right: which, and so the grouping, the scope checker finds by the name
    Joined(Box<Cof>, TokIx, Box<Cof>),
    /// `∀ i. φ`, by whatever name
    Forall {
        kw: TokIx,
        name: TokIx,
        dot: TokIx,
        body: Box<Cof>,
    },
    Paren {
        open: TokIx,
        inner: Box<Cof>,
        close: TokIx,
    },
    /// a cofibration variable
    Var(TokIx),
}

/// Copied by a loop, as [`Level`] is.
impl Clone for Cof {
    fn clone(&self) -> Cof {
        enum Step<'a> {
            Down(&'a Cof),
            Up(&'a Cof),
        }
        use Step::{Down, Up};
        let (mut todo, mut done) = (vec![Down(self)], Vec::new());
        let pop = |done: &mut Vec<Cof>| Box::new(done.pop().expect("a child's copy"));
        while let Some(step) = todo.pop() {
            match step {
                Down(Cof::Eq(r, eq, s)) => done.push(Cof::Eq(*r, *eq, *s)),
                Down(Cof::Var(x)) => done.push(Cof::Var(*x)),
                Down(c @ (Cof::Forall { body: a, .. } | Cof::Paren { inner: a, .. })) => {
                    todo.extend([Up(c), Down(a)]);
                }
                Down(c @ Cof::Joined(a, _, b)) => {
                    todo.extend([Up(c), Down(b), Down(a)]);
                }
                Up(Cof::Forall { kw, name, dot, .. }) => {
                    let (kw, name, dot, body) = (*kw, *name, *dot, pop(&mut done));
                    done.push(Cof::Forall {
                        kw,
                        name,
                        dot,
                        body,
                    });
                }
                Up(Cof::Paren { open, close, .. }) => {
                    let (open, inner, close) = (*open, pop(&mut done), *close);
                    done.push(Cof::Paren { open, inner, close });
                }
                Up(Cof::Joined(_, op, _)) => {
                    let b = pop(&mut done);
                    let a = pop(&mut done);
                    done.push(Cof::Joined(a, *op, b));
                }
                Up(Cof::Eq(..) | Cof::Var(_)) => unreachable!("a leaf has no way up"),
            }
        }
        done.pop().expect("the root's copy")
    }
}

/// Printed by a loop, as [`Level`] is.
impl fmt::Debug for Cof {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        deep::write(f, self, |c, out| match c {
            Cof::Eq(r, eq, s) => deep::tuple(out, "Eq", [Field(r), Field(eq), Field(s)]),
            Cof::Joined(a, op, b) => {
                deep::tuple(out, "Joined", [Tree(&**a), Field(op), Tree(&**b)])
            }
            Cof::Forall {
                kw,
                name,
                dot,
                body,
            } => {
                let body = ("body", Tree(&**body));
                let fields = [
                    ("kw", Field(kw)),
                    ("name", Field(name)),
                    ("dot", Field(dot)),
                    body,
                ];
                deep::record(out, "Forall", fields);
            }
            Cof::Paren { open, inner, close } => {
                let inner = ("inner", Tree(&**inner));
                deep::record(
                    out,
                    "Paren",
                    [("open", Field(open)), inner, ("close", Field(close))],
                );
            }
            Cof::Var(x) => deep::tuple(out, "Var", [Field(x)]),
        })
    }
}

/// Freed by a loop, as [`Level`] is.
impl Drop for Cof {
    fn drop(&mut self) {
        fn take(c: &mut Cof, todo: &mut Vec<Cof>) {
            let mut one = |c: &mut Box<Cof>| {
                if !matches!(**c, Cof::Eq(..) | Cof::Var(_)) {
                    todo.push(std::mem::replace(&mut **c, Cof::Var(TokIx::default())));
                }
            };
            match c {
                Cof::Eq(..) | Cof::Var(_) => {}
                Cof::Forall { body: a, .. } | Cof::Paren { inner: a, .. } => one(a),
                Cof::Joined(a, _, b) => {
                    one(a);
                    one(b);
                }
            }
        }
        let mut todo = Vec::new();
        take(self, &mut todo);
        while let Some(mut c) = todo.pop() {
            take(&mut c, &mut todo);
        }
    }
}

#[derive(Copy, Clone, Debug)]
pub enum Dim {
    /// the numeral `0` or `1` (which one, the token says)
    End(TokIx),
    Var(TokIx),
}

pub enum Level {
    Num(TokIx),
    /// a level parameter's name; or a blank, `_` or `?ℓ3`, whose token is no name
    Var(TokIx),
    /// `ℓ + n`
    Plus(Box<Level>, TokIx, TokIx),
    /// `ℓ ⊔ ℓ'`
    Max(Box<Level>, TokIx, Box<Level>),
    Paren {
        open: TokIx,
        inner: Box<Level>,
        close: TokIx,
    },
}

/// Copied by a loop, for the reason that it is freed by one (below): the derived `Clone` recurses.
impl Clone for Level {
    fn clone(&self) -> Level {
        enum Step<'a> {
            Down(&'a Level),
            Up(&'a Level),
        }
        use Step::{Down, Up};
        let (mut todo, mut done) = (vec![Down(self)], Vec::new());
        let pop = |done: &mut Vec<Level>| Box::new(done.pop().expect("a child's copy"));
        while let Some(step) = todo.pop() {
            match step {
                Down(Level::Num(n)) => done.push(Level::Num(*n)),
                Down(Level::Var(x)) => done.push(Level::Var(*x)),
                Down(l @ (Level::Plus(a, ..) | Level::Paren { inner: a, .. })) => {
                    todo.extend([Up(l), Down(a)]);
                }
                Down(l @ Level::Max(a, _, b)) => todo.extend([Up(l), Down(b), Down(a)]),
                Up(Level::Plus(_, plus, n)) => {
                    let a = pop(&mut done);
                    done.push(Level::Plus(a, *plus, *n));
                }
                Up(Level::Paren { open, close, .. }) => {
                    let (open, inner, close) = (*open, pop(&mut done), *close);
                    done.push(Level::Paren { open, inner, close });
                }
                Up(Level::Max(_, max, _)) => {
                    let b = pop(&mut done);
                    let a = pop(&mut done);
                    done.push(Level::Max(a, *max, b));
                }
                Up(Level::Num(_) | Level::Var(_)) => unreachable!("a leaf has no way up"),
            }
        }
        done.pop().expect("the root's copy")
    }
}

/// Printed by a loop, for the same reason ([`deep`]).
impl fmt::Debug for Level {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        deep::write(f, self, |l, out| match l {
            Level::Num(n) => deep::tuple(out, "Num", [Field(n)]),
            Level::Var(x) => deep::tuple(out, "Var", [Field(x)]),
            Level::Plus(a, plus, n) => {
                deep::tuple(out, "Plus", [Tree(&**a), Field(plus), Field(n)])
            }
            Level::Max(a, max, b) => deep::tuple(out, "Max", [Tree(&**a), Field(max), Tree(&**b)]),
            Level::Paren { open, inner, close } => {
                let inner = ("inner", Tree(&**inner));
                deep::record(
                    out,
                    "Paren",
                    [("open", Field(open)), inner, ("close", Field(close))],
                );
            }
        })
    }
}

/// Freed by a loop. A `+` chain `ℓ + m + n …` is the grammar's one left recursion, read by a loop
/// (`parse::level_plus`), so it can be longer than any stack is deep. Whatever else nests was followed by
/// the parser from the top of its stack, and the tree may be let go of far lower, or on a smaller one.
impl Drop for Level {
    fn drop(&mut self) {
        fn take(l: &mut Level, todo: &mut Vec<Level>) {
            let mut one = |l: &mut Box<Level>| {
                if !matches!(**l, Level::Num(_) | Level::Var(_)) {
                    todo.push(std::mem::replace(&mut **l, Level::Num(TokIx::default())));
                }
            };
            match l {
                Level::Num(_) | Level::Var(_) => {}
                Level::Plus(a, ..) | Level::Paren { inner: a, .. } => one(a),
                Level::Max(a, _, b) => {
                    one(a);
                    one(b);
                }
            }
        }
        let mut todo = Vec::new();
        take(self, &mut todo);
        while let Some(mut l) = todo.pop() {
            take(&mut l, &mut todo);
        }
    }
}

/// `(x y : A)` or `{x y : A}`: names (possibly `_`) sharing one type, with its brackets.
#[derive(Clone, Debug)]
pub struct TypedBinder {
    pub open: TokIx,
    pub names: Vec<TokIx>,
    pub colon: TokIx,
    pub ty: ExprId,
    pub close: TokIx,
}

/// Π/telescope binders.
#[derive(Clone, Debug)]
pub enum Binder {
    /// `(x y : A)`
    Typed(TypedBinder),
    /// `{x y : A}` or `⦃x y : A⦄`
    Implicit(TypedBinder),
    /// `[φ]`
    Cof { open: TokIx, cof: Cof, close: TokIx },
}

#[derive(Clone, Debug)]
pub enum LamBinder {
    Name(TokIx),
    Underscore(TokIx),
    /// `{x}` or `{x = y}`, or either in `⦃ ⦄`
    Implicit {
        open: TokIx,
        name: TokIx,
        rename: Option<(TokIx, TokIx)>,
        close: TokIx,
    },
    /// `(x y : A)`
    Typed(TypedBinder),
    /// `(p , q , …)` — a tuple pattern, components as expressions
    Tuple {
        open: TokIx,
        elems: Vec<ExprId>,
        close: TokIx,
    },
    /// `record { x = p; y = q }`: a record's pattern, each field's `val` a pattern as an expression
    Record {
        kw: TokIx,
        open: TokIx,
        fields: Vec<RecField>,
        close: TokIx,
    },
    /// `((p , q) : A)` or `(record { x = p } : A)`: a tuple pattern or a record's, with its type
    Annotated {
        open: TokIx,
        pat: AnnotatedPat,
        colon: TokIx,
        ty: ExprId,
        close: TokIx,
    },
}

/// The pattern of a [`LamBinder::Annotated`].
#[derive(Clone, Debug)]
pub enum AnnotatedPat {
    /// as [`LamBinder::Tuple`]
    Tuple {
        open: TokIx,
        elems: Vec<ExprId>,
        close: TokIx,
    },
    /// as [`LamBinder::Record`]
    Record {
        kw: TokIx,
        open: TokIx,
        fields: Vec<RecField>,
        close: TokIx,
    },
}

impl AnnotatedPat {
    /// Its parts, each a pattern as an expression, in the order written: a tuple's components, or the values of a record's fields.
    pub fn parts(&self) -> impl Iterator<Item = ExprId> + '_ {
        // (one iterator for either variant: the slice that the other one would fill stays empty)
        let (elems, fields): (&[ExprId], &[RecField]) = match self {
            AnnotatedPat::Tuple { elems, .. } => (elems, &[]),
            AnnotatedPat::Record { fields, .. } => (&[], fields),
        };
        elems.iter().copied().chain(fields.iter().map(|f| f.val))
    }
}

/// One statement of a `do` block.
#[derive(Clone, Debug)]
pub enum Stmt {
    /// `b ← e`: `b` is one binder of a λ
    Bind {
        binder: LamBinder,
        arrow: TokIx,
        val: ExprId,
    },
    /// `let lhs (: A)? = e`, with no `in`: it holds for the statements after it
    Let {
        kw: TokIx,
        lhs: LetLhs,
        ty: Option<(TokIx, ExprId)>,
        eq: TokIx,
        val: ExprId,
    },
    /// `e`
    Expr(ExprId),
}

#[derive(Clone, Debug)]
pub enum LetLhs {
    Name(TokIx),
    /// `instance x`: the name
    Instance(TokIx),
    Tuple {
        open: TokIx,
        elems: Vec<ExprId>,
        close: TokIx,
    },
    /// `record { x = p; y = q }`, as [`LamBinder::Record`]
    Record {
        kw: TokIx,
        open: TokIx,
        fields: Vec<RecField>,
        close: TokIx,
    },
}

// ---------------------------------------------------------------------------- declarations

#[derive(Clone, Debug)]
pub enum Decl {
    Fixity(Fixity),
    /// `f {ℓ̄} : A` — the level parameters, if any, are the brace group of bare names between
    /// the name and the colon, as on `data`/`record`/`module` heads
    Sig {
        name: TokIx,
        levels: Option<LevelParams>,
        colon: TokIx,
        ty: ExprId,
    },
    /// `f = e` or a clause `f p̄ = e`, with an optional `where` block
    Def {
        lhs: ExprId,
        eq: TokIx,
        body: ExprId,
        wh: Option<Block<DeclId>>,
    },
    Data(DataDecl),
    Record(RecordDecl),
    Mutual(Block<DeclId>),
    /// `module _ {ℓ̄} Γ where` or `mod X {ℓ̄} Γ where`; or the header's line `module {ℓ̄} Γ` or `mod M {ℓ̄} Γ where`, whose body is every declaration of the file ([`Cst::module_line`])
    Module {
        kw: TokIx,
        /// `None`: the header's line. Its `body.kw` is its `where`, or the token of the layout that ends it
        underscore: Option<TokIx>,
        /// of the header's line, the name behind `mod`
        own: Option<TokIx>,
        /// `X`, which `underscore` is too
        name: Option<TokIx>,
        /// it has a name and no parameters, holds `use` lines alone, and only such blocks stand between it and the header
        in_the_header: bool,
        /// of a named block that is opened again: the names of its parameters, but for a first group in braces, which is `levels`
        again: Vec<LamBinder>,
        levels: Option<LevelParams>,
        params: Vec<Binder>,
        body: Block<DeclId>,
    },
    Use(UseDecl),
    /// `mod B`: this module has the child `B`
    Mod {
        kw: TokIx,
        name: TokIx,
    },
    Open(OpenDecl),
    /// `ruleset S = L`: `L` is a rewriting form's list (one entry, or a tuple of entries, each perhaps marked `←`)
    Ruleset {
        kw: TokIx,
        name: TokIx,
        eq: TokIx,
        list: ExprId,
    },
    /// `unfolding f g`, a line of its own: directly under a definition's signature, above its clauses, or first in a
    /// `mutual` or `module _` block
    Unfolding {
        kw: TokIx,
        names: Vec<TokIx>,
    },
    /// `unfolding K = (f, g)`: a name for unfolding `f` and `g`. One name needs no parentheses.
    Bundle {
        kw: TokIx,
        name: TokIx,
        eq: TokIx,
        names: Vec<TokIx>,
        last: TokIx,
    },
    /// a declaration with a mark in front of it: `pub D`, `unfoldable D`, `abbrev D`, `axiom D`
    Marked {
        kw: TokIx,
        mark: Mark,
        inner: DeclId,
    },
}

impl Decl {
    /// A `use` or `mod` line of the header.
    pub fn is_of_the_header(&self) -> bool {
        match self {
            Decl::Use(line) => !line.in_the_body,
            _ => matches!(self, Decl::Mod { .. }),
        }
    }

    pub fn is_the_module_line(&self) -> bool {
        matches!(self, Decl::Module { underscore, .. } if underscore.is_none())
    }
}

/// What stands in front of a [`Decl::Marked`].
#[derive(Clone, Debug)]
pub enum Mark {
    /// `pub`: whoever can name the module can name what `D` declares or brings in
    Pub,
    /// `unfoldable`: whoever can name what `D` declares or brings in may unfold it
    Unfoldable,
    /// `abbrev`: what `D` declares unfolds wherever all that its own `unfolding` line names does; with no such
    /// line, everywhere
    Abbreviation,
    /// `axiom`: `D` is a signature, and what it declares has that type and no body
    Axiom,
    /// `pattern`, in front of `abbrev`: the name that `D` declares may head a pattern. It is no reserved word
    Pattern,
    /// `instance`: `D` is a signature, and what it declares may fill an omitted `⦃x⦄`. It is no reserved word
    Instance,
}

#[derive(Copy, Clone, PartialEq, Eq, Debug)]
pub enum Assoc {
    Non,
    Left,
    Right,
}

#[derive(Clone, Debug)]
pub struct Fixity {
    pub kw: TokIx,
    pub assoc: Assoc,
    pub level: TokIx,
    pub names: Vec<TokIx>,
}

impl Fixity {
    fn last(&self) -> TokIx {
        *self.names.last().unwrap_or(&self.level)
    }
}

/// `{ℓ ℓ'}`: level parameter names — after a data type's, record's, module's or definition's name,
/// before the colon (or the parameters).
#[derive(Clone, Debug)]
pub struct LevelParams {
    pub open: TokIx,
    pub names: Vec<TokIx>,
    /// `h ≥ ℓ`, in the order of `names`
    pub bounds: Vec<LevelBound>,
    pub close: TokIx,
}

/// `name ≥ least`, among [`LevelParams`].
#[derive(Clone, Debug)]
pub struct LevelBound {
    pub name: TokIx,
    pub least: Level,
    /// the parentheses round it, unless it is the only parameter
    pub parentheses: Option<(TokIx, TokIx)>,
}

/// A layout block: the keyword that opened it and its items.
#[derive(Clone, Debug)]
pub struct Block<T> {
    pub kw: TokIx,
    pub items: Vec<T>,
}

#[derive(Clone, Debug)]
pub struct DataDecl {
    pub kw: TokIx,
    pub name: TokIx,
    pub levels: Option<LevelParams>,
    pub params: Vec<Binder>,
    pub colon: TokIx,
    pub ty: ExprId,
    pub cons: Block<ConDecl>,
}

#[derive(Clone, Debug)]
pub enum ConDecl {
    /// `c₁ c₂ : T`
    Con {
        names: Vec<TokIx>,
        colon: TokIx,
        ty: ExprId,
    },
    Fixity(Fixity),
}

#[derive(Clone, Debug)]
pub struct RecordDecl {
    pub kw: TokIx,
