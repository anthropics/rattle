// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The names that a term binds and mentions, read off its tree with no session, so with nothing at hand that says what a name means:
//! [`names_in_term`]. And the same of a whole file: [`names_in_file`].
//!
//! The walk goes through a term as the scope checker does (`Scoper::term`), and through a file's declarations likewise (`Scoper::file`), and
//! brings each name into scope and takes it out again at the same points. It looks nothing up. Whoever changes what a form binds, or
//! how far, changes it in both places: the tests `term_names::the_walk_and_the_scope_checker_agree` and
//! `term_names::the_walk_of_a_file_and_the_scope_checker_agree` hold the two against each other. Each `match` here on a kind of tree names all the
//! variants, or hands the rest to one that does, so that a new form does not compile until its names are decided.

use super::{DO_BIND, DO_THEN, Dotted, LIST_CONS, LIST_NIL};
use crate::cst::{self, Cst, Decl, DeclId, Expr, ExprId, Item};
use crate::error::SyntaxError;
use crate::hash::TextMap;
use crate::plugin::Refusal;
use crate::span::Span;
use crate::token::{Guests, SyntaxImport, TokIx, TokKind, Tokens};

/// What [`names_in_term`] finds. Each list is in the order in which the names stand in the text.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct TermNames {
    pub bound: Vec<Bound>,
    pub mentioned: Vec<Mentioned>,
    /// The explicit binders of the λs with which the term begins, through parentheses: where each name is written ([`Bound::at`]), or `None` for `_` and for a pattern. Empty
    /// for a file.
    pub leading: Vec<Option<Span>>,
}

/// A name that a term binds.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Bound {
    pub name: String,
    /// where the name is written
    pub at: Span,
    /// The stretch of the text in which the name means this binder, but for the scope of a binder of the same spelling inside it.
    /// It begins where the name comes into scope: after its own group of binders, after the value of its `let` or `←`, after its
    /// case's left side. It ends where the form that binds the name ends. So in `(x : A) (y : B x) → C` the scope of `x` is
    /// ` (y : B x) → C` and that of `y` is ` → C`. Two scopes of a term's binders lie one inside the other, or apart.
    pub scope: Span,
    /// The name stands in the left side of a case of an `elim`, where a constructor's name could stand. It binds unless the scope in which
    /// the term is read makes it such a name, or a part of an operator, or a section of one (its name with only some of its holes kept):
    /// only a reading of the term in that scope tells ([`crate::session::entry::Built::pattern_variables`] lists those that bind). If it does not bind, it is a mention, its `scope` says nothing, and a mention that
    /// has it for its [`Mentioned::binder`] means what the name means outside the case. So a host that must be sure treats such a name
    /// as both bound and mentioned.
    pub in_pattern: bool,
    pub kind: BoundKind,
}

/// What kind of name a [`Bound`] is. A term binds variables alone.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BoundKind {
    /// a variable: of a λ, a Π, a `let`, a `←`, a pattern, a telescope
    Variable,
    /// a level parameter, `{ℓ}` after a declared name or `module _`. Only a level's name means it ([`MentionKind::Level`])
    Level,
    /// A name that a declaration declares: a definition, a data type, a constructor, a record, a field, a set of lemmas, a function of
    /// a `where` block.
    Declared,
    /// a name that an `open` line brings
    Opened,
}

/// A name that a term mentions.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Mentioned {
    pub name: String,
    /// Where the name is written. A name that a `do` block stands for is written nowhere: this is its `←`, or for `◌>>◌` the whole statement.
    pub at: Span,
    pub kind: MentionKind,
    /// Where the binder stands that the name means, if the term itself binds it ([`Bound::at`]): the nearest one around the mention that
    /// is spelled like its [`Mentioned::head`]. `None`: the name is free in the term, and means whatever the scope around the term says.
    /// The names that a host has to supply are among the free ones; so are the parts of operators and a tactic's words.
    /// [`names_in_term`] lists the mentions that no binder takes.
    pub binder: Option<Span>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MentionKind {
    /// One word. Which words are parts of operators, or words of a tactic's call, depends on all that is in scope. So each word of `a + b`
    /// is given by itself, `+` and not `◌+◌`, and is matched to the term's binders by its own spelling alone: in `λ ⟨◌⟩ a. ⟨ a ⟩` the `⟨`
    /// has no binder, and in `λ at. rw e at h` the second `at` has one. A host that must be sure looks at whether the term binds an
    /// operator's name ([`crate::fixity::is_operator_name`]).
    Name,
    /// A dotted name, `A.b.c`, whole: where the module ends in it only a look-up knows. Its first name is read as a name by itself is,
    /// and after a variable the others are projections.
    Path {
        /// it is written after `package.`, which is no part of [`Mentioned::name`]: its first name is a library's, whatever the term binds
        rooted: bool,
    },
    /// A level's name, as in `Type ℓ`. It is looked up among the level parameters alone, and no term binds one: a declaration does
    /// ([`BoundKind::Level`]).
    Level,
}

impl Mentioned {
    /// The name that is looked up where the mention stands: a path's first name, and otherwise the whole.
    pub fn head(&self) -> &str {
        // (no name holds a dot, escaped or not)
        self.name.split('.').next().unwrap_or(&self.name)
    }
}

/// The names that the antt term written at `at`, a range of `src`, binds and mentions, with `syntax` in force and the plug-ins among
/// `guests` saying where their uses end. The term is lexed, laid out and parsed, and nothing is looked up: no session is needed. For a
/// host that has to know which of its own names a term needs, and which it hides, before the term is built.
///
/// Each name is given in its canonical spelling, as [`Tokens::text`] gives it: `«in»` is `in`. [`crate::names::written`] writes it back into
/// antt's text. Each place is a range of `src`.
///
/// Left out: `_`, which binds nothing; a label, which is looked up in a type and not in the scope (`.f`, the `x` of `{x = e}`, a field of
/// a record literal); a hole's name; comments and quoted texts; and all that stands in a use of `syntax`, which is its plug-in's to read
/// ([`crate::plugin::uses_in_term_with`] lists the uses).
///
/// Some mentions do not go by the nearest binder. A level's name and a path after `package.` have none ([`MentionKind`]). Nor has a name
/// after `unfold`, which means a definition. And a `do` block mentions `◌>>=◌` at each `←`, and `◌>>◌` at each statement that is an
/// expression with another statement after it: both mean what they mean where the block begins. A list `[ a, b ]` mentions `◌∷◌` at its
/// opening bracket and `[]` at its closing one.
///
/// Refused: an `at` that is no range of `src`; what the lexer, the layout or the parser refuses, at its place and in its words; and a term
/// that is nested deeper than the stack of `guests` can follow. What only the scope checker refuses is not refused here, and of such a
/// term the answer follows the text's shape: a name that one λ binds twice has two binders.
pub fn names_in_term(
    src: &str,
    at: Span,
    syntax: &[SyntaxImport],
    guests: Guests<'_>,
) -> Result<TermNames, Refusal> {
    // (The lines of these tokens are not those of `src`, and a refusal of the layout's or the parser's may name a token's place by its
    // line. So a refusal is made again over tokens that carry the lines of `src`, for which all of `src` is gone through.)
    let toks = crate::plugin::tokens_in_term(src, at, syntax, guests)?;
    names_of(src, at, toks, guests.stack).or_else(|_| {
        let lines = crate::span::LineMap::new(src);
        let toks = crate::token::lex_stretch(src, at, syntax, &lines, guests)?;
        Ok(names_of(src, at, toks, guests.stack)?)
    })
}

/// [`names_in_term`] of the term's tokens.
fn names_of(
    src: &str,
    at: Span,
    toks: Tokens,
    stack: antt_terms::StackBudget,
) -> Result<TermNames, SyntaxError> {
    let toks = crate::layout::layout_term(src, toks)?;
    let (cst, term) = crate::parse::parse_term(src, &toks, 0, stack)?;
    names_in_expr((src, &toks, &cst), term, stack)
        .ok_or_else(|| SyntaxError::too_deep(at, stack.bytes()))
}

/// [`names_in_term`] of a term that is parsed already. `None`: it is nested too deep.
pub(super) fn names_in_expr(
    (src, toks, cst): (&str, &Tokens, &Cst),
    term: ExprId,
    stack: antt_terms::StackBudget,
) -> Option<TermNames> {
    let mut walk = Walk {
        src,
        toks,
        cst,
        stack,
        found: TermNames::default(),
        open: Vec::new(),
        around_the_do: None,
        innermost: TextMap::default(),
        too_deep: false,
        decls: Vec::new(),
        in_a_where: false,
        definition: None,
        ahead: Default::default(),
        came_ahead: Vec::new(),
    };
    walk.expr(term);
    if walk.too_deep {
        return None;
    }
    // (a group's type is read before its names are bound, and a `←`'s value before its binder)
    let mut found = walk.found;
    found.leading = leading(toks, cst, term);
    found.bound.sort_by_key(|b| b.at.start);
    found.mentioned.sort_by_key(|m| m.at.start);
    Some(found)
}

/// [`TermNames::leading`]
fn leading(toks: &Tokens, cst: &Cst, mut term: ExprId) -> Vec<Option<Span>> {
    use cst::LamBinder::{Annotated, Implicit, Name, Record, Tuple, Typed, Underscore};
    let named = |t: &TokIx| (toks.kind(*t) == TokKind::Name).then(|| toks.span(*t));
    let mut all = Vec::new();
    loop {
        term = match cst.expr(term) {
            Expr::Lam { binders, body, .. } => {
                for binder in binders {
                    match binder {
                        Name(t) => all.push(named(t)),
                        Typed(group) => all.extend(group.names.iter().map(named)),
                        Underscore(_) | Tuple { .. } | Record { .. } | Annotated { .. } => {
                            all.push(None);
                        }
                        Implicit { .. } => {}
                    }
                }
                *body
            }
            Expr::Seq(items) => {
                let [Item::Paren { inner, .. }] = items[..] else {
                    return all;
                };
                inner
            }
            Expr::Let { .. }
            | Expr::Unfold { .. }
            | Expr::Do(_)
            | Expr::Pi { .. }
            | Expr::Arrow { .. } => return all,
        };
    }
}

/// What [`names_in_file`] finds.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct FileNames {
    /// Where each declaration stands, in the order of the text, with its marks and its `where` block. A signature and each clause are
    /// declarations apart. A `module _` block is given as its header, from `module` to `where`, and then each declaration in it; a `mutual`
    /// block as its members.
    pub decls: Vec<Span>,
    /// What the file binds and mentions, as [`names_in_term`] gives it of a term. Each [`Bound::scope`] is a range of the file, so what is in
    /// scope at a place is what has that place in its scope.
    pub names: TermNames,
}

/// The names that the antt file `src` binds and mentions, with the plug-ins among `guests` saying where the uses of their syntax end. The file is
/// lexed, laid out and parsed, and nothing is looked up: no session is needed, and no import is read. For a host that has to know
/// which names are in scope at a place of a file, a use of its syntax say ([`crate::plugin::uses_in_file_with`] lists the uses), before
/// the file is checked.
///
/// All that [`names_in_term`] says of a term holds here of each term of the file. Beside variables a file binds level parameters, the names
/// that it declares, and those that its `open` lines bring ([`BoundKind`]). What a `use` line brings is bound nowhere in the file: a
/// mention of it is free. So is a mention of what the `*` of a record's `open` line brings.
///
/// WHICH BINDER A MENTION MEANS. The scope checker looks among the variables first. So a variable hides a declared or an opened name of its
/// spelling wherever both are in scope, whichever of them came later; among variables, and among the rest, the one whose scope begins
/// last. (A record's field counts as a variable in the fields after it.) [`Mentioned::binder`] goes by that.
///
/// In a clause's left side each name counts as in a case's ([`Bound::in_pattern`]), but for the function's own name and the parts of it, where a
/// signature stands before the clause; with none, those too.
///
/// AHEAD OF ITS DECLARATION a name is in scope in two places. In a `mutual` block each signature's name, each data type and each constructor
/// reaches the whole block. And a function of a `where` block, or a name that is opened there, reaches its clause's right side, which stands above the block.
///
/// WHERE A SCOPE SAYS TOO MUCH, being one range. A `where` block's function does not reach the functions before it in the block, which its
/// scope spans. And in a `where` block the scope checker refuses the name of the function that the block stands under, and those of the other
/// functions of that one's `mutual` block, whose scopes span it too. Of constructors that share a name the nearest is given, though the type
/// chooses; in the fields and indices of their own declaration or `mutual` block the name means an outer block's constructors, if any.
///
/// What a named block binds ends with it, and is not seen again where the block is opened a second time.
///
/// Refused: what the lexer, the layout or the parser refuses, and a file that is nested deeper than the stack of `guests` can follow.
pub fn names_in_file(src: &str, guests: Guests<'_>) -> Result<FileNames, SyntaxError> {
    let toks = crate::layout::layout(src, crate::token::lex_with(src, guests)?)?;
    let cst = crate::parse::parse(src, &toks, guests.stack)?;
    names_in_parsed((src, &toks, &cst), guests.stack)
        .ok_or_else(|| SyntaxError::too_deep(Span::new(0, src.len()), guests.stack.bytes()))
}

/// [`names_in_file`] of a file that is parsed already. `None`: it is nested too deep.
pub(super) fn names_in_parsed(
    (src, toks, cst): (&str, &Tokens, &Cst),
    stack: antt_terms::StackBudget,
) -> Option<FileNames> {
    let mut walk = Walk {
        src,
        toks,
        cst,
        stack,
        found: TermNames::default(),
        open: Vec::new(),
        around_the_do: None,
        innermost: TextMap::default(),
        too_deep: false,
        decls: Vec::new(),
        in_a_where: false,
        definition: None,
        ahead: Default::default(),
        came_ahead: Vec::new(),
    };
    let last = walk.block(&cst.file, TokIx::default());
    walk.leave(0, last);
    if walk.too_deep {
        return None;
    }
    let (mut names, mut decls) = (walk.found, walk.decls);
    // (the header's `module` line is walked after the `use` lines below it)
    decls.sort_by_key(|at| at.start);
    names.bound.sort_by_key(|b| b.at.start);
    names.mentioned.sort_by_key(|m| m.at.start);
    Some(FileNames { decls, names })
}

struct Walk<'a> {
    src: &'a str,
    toks: &'a Tokens,
    cst: &'a Cst,
    stack: antt_terms::StackBudget,
    found: TermNames,
    /// the binders in scope, innermost last
    open: Vec<Open<'a>>,
    /// how many binders are in scope where the innermost `do` block around the walk begins: there a nested action's `◌>>=◌` is looked up
    around_the_do: Option<usize>,
    /// for each spelling that is bound here, the place in `open` of its innermost binder: a mention costs a look-up, and passes over
    /// binders of its own spelling alone
    innermost: TextMap<&'a str, usize>,
    /// the walk has run out of stack, and has gone no further down since
    too_deep: bool,
    /// where each declaration stands ([`FileNames::decls`])
    decls: Vec<Span>,
    /// the walk stands in a `where` block, whose declarations are parts of their clause and are not listed
    in_a_where: bool,
    /// The definition in hand: the name in its signature, and how many names were in scope before that. Its level parameters reach its clauses.
    definition: Option<(TokIx, usize)>,
    /// The names that came into scope ahead of their declarations: those of a `mutual` block's members, and of a `where` block's. Each with its
    /// number in [`TermNames::bound`], and whether it is in scope now.
    ahead: crate::hash::Map<TokIx, (usize, bool)>,
    /// those names, in the order in which they came
    came_ahead: Vec<TokIx>,
}

/// A binder in scope.
struct Open<'a> {
    name: &'a str,
    /// its number in [`TermNames::bound`]
    bound: usize,
    /// the place in [`Walk::open`] of the binder of the same spelling that it hides
    hides: Option<usize>,
    life: Life,
    /// A variable to the scope checker, which looks among variables first: so it hides a declared or an opened name of its spelling,
    /// whichever of the two came into scope later. (A field is one, for the fields after it.)
    local: bool,
}

/// How long a name stays in scope.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Life {
    /// to the end of the form, or of the declaration, that binds it
    Form,
    /// to the end of the block that its declaration stands in: what a `module _` header binds, what an `open` line brings
    Block,
    /// beyond that too, where the block is a `module _`: what is declared in one is declared for what follows it
    Beyond,
}

impl Walk<'_> {
    /// Whether the stack has run out, here or earlier. [`Self::expr`], [`Self::pattern`] and [`Self::cof`] ask first of all, and every cycle
    /// of the walk goes through one of them.
    fn gives_out(&mut self) -> bool {
        self.too_deep |= self.stack.exhausted();
        self.too_deep
    }

    fn last(&self, e: ExprId) -> TokIx {
        self.cst.expr_toks(e).1
    }

    /// The name at `t` comes into scope after the token `after`. [`Self::leave`] says where its scope ends.
    fn bind(&mut self, t: TokIx, after: TokIx, in_pattern: bool) {
        // (`_` binds nothing; a numeral comes here as a field's label)
        if !matches!(self.toks.kind(t), TokKind::Name | TokKind::Numeral(_)) {
            return;
        }
        let (name, bound) = (self.toks.text(self.src, t), self.found.bound.len());
        let hides = self.innermost.insert(name, self.open.len());
        self.open.push(Open {
            name,
            bound,
            hides,
            life: Life::Form,
            local: true,
        });
        self.found.bound.push(Bound {
            name: name.to_string(),
            at: self.toks.span(t),
            scope: Span::at(self.toks.span(after).end as usize),
            in_pattern,
            kind: BoundKind::Variable,
        });
    }

    /// [`Self::bind`] of a name of this kind, which stays in scope so long.
    fn bind_as(&mut self, kind: BoundKind, life: Life, t: TokIx, after: TokIx) {
        let before = self.found.bound.len();
        self.bind(t, after, false);
        if let (Some(b), Some(open)) = (self.found.bound.get_mut(before), self.open.last_mut()) {
            (b.kind, open.life, open.local) = (kind, life, kind == BoundKind::Variable);
        }
    }

    /// The declaration at hand declares the name at `t`, which comes into scope after `after`. If it was in scope ahead of that, it has its
    /// binder already: it stays in scope, or comes back into it.
    fn declare(&mut self, t: TokIx, after: TokIx) {
        match self.ahead.get_mut(&t) {
            None => self.bind_as(BoundKind::Declared, Life::Beyond, t, after),
            Some((_, true)) => {}
            Some((bound, open)) => {
                let (name, bound) = (self.toks.text(self.src, t), *bound);
                *open = true;
                let hides = self.innermost.insert(name, self.open.len());
                self.open.push(Open {
                    name,
                    bound,
                    hides,
                    life: Life::Beyond,
                    local: false,
                });
            }
        }
    }

    /// [`Self::leave`], but that the names which stay longer than `life` stay.
    fn leave_all_of(&mut self, life: Life, outside: usize, last: TokIx) {
        let stay: Vec<(&str, usize, Life, bool)> = (self.open[outside..].iter())
            .filter(|open| open.life > life)
            .map(|open| (open.name, open.bound, open.life, open.local))
            .collect();
        self.leave(outside, last);
        for (name, bound, life, local) in stay {
            let hides = self.innermost.insert(name, self.open.len());
            self.open.push(Open {
                name,
                bound,
                hides,
                life,
                local,
            });
        }
    }

    /// All but the first `outside` of the binders in scope go out of it, after the token `last`.
    fn leave(&mut self, outside: usize, last: TokIx) {
        for gone in self.open.drain(outside..).rev() {
            self.found.bound[gone.bound].scope.end = self.toks.span(last).end;
            match gone.hides {
                Some(outer) => self.innermost.insert(gone.name, outer),
                None => self.innermost.remove(gone.name),
            };
        }
    }

    /// A mention that only the first `among` of the binders in scope can take.
    fn mention(&mut self, name: &str, at: Span, kind: MentionKind, among: usize) {
        let (name, binder) = (name.to_string(), None);
        let mut m = Mentioned {
            name,
            at,
            kind,
            binder,
        };
        // The nearest binder of the spelling that `takes` it.
        let nearest = |walk: &Self, takes: &dyn Fn(&Open<'_>, usize) -> bool| {
            let mut nearest = walk.innermost.get(m.head()).copied();
            while let Some(place) = nearest.filter(|&place| !takes(&walk.open[place], place)) {
                nearest = walk.open[place].hides;
            }
            nearest
        };
        let is_level =
            |walk: &Self, open: &Open<'_>| walk.found.bound[open.bound].kind == BoundKind::Level;
        let nearest = match kind {
            // (a level's name means a level parameter, and nothing else does)
            MentionKind::Level => nearest(self, &|open, _| is_level(self, open)),
            // (as the scope checker looks: among the variables, and only then among what is declared and opened)
            _ => nearest(self, &|open, place| open.local && place < among).or_else(|| {
                nearest(self, &|open, _| {
                    !open.local && !is_level(self, open) && among > 0
                })
            }),
        };
        m.binder = nearest.map(|place| self.found.bound[self.open[place].bound].at);
        self.found.mentioned.push(m);
    }

    /// [`Self::mention`] of the name at `t`, dotted or not.
    fn named(&mut self, t: TokIx, among: usize) {
        let Dotted { rooted, names } = Dotted::at(self.src, self.toks, t);
        let kind = match self.toks.kind(t) {
            TokKind::QName => MentionKind::Path { rooted },
            _ => MentionKind::Name,
        };
        self.mention(
            names,
            self.toks.span(t),
            kind,
            if rooted { 0 } else { among },
        );
    }

    /// [`Self::named`] of a name that means something declared, whatever variables are in scope: a definition after `unfold` or on an `unfolding`
    /// line, the record of an `open` line.
    fn definition_named(&mut self, t: TokIx) {
        self.named(t, 0);
        let m = self.found.mentioned.last_mut().expect("just made");
        if m.kind == (MentionKind::Path { rooted: true }) {
            return;
        }
        let mut nearest = self.innermost.get(m.head()).copied();
        while let Some(place) = nearest {
            let b = &self.found.bound[self.open[place].bound];
            if b.kind == BoundKind::Declared {
                m.binder = Some(b.at);
                break;
            }
            nearest = self.open[place].hides;
        }
    }

    fn exprs(&mut self, es: &[ExprId]) {
        for &e in es {
            self.expr(e);
        }
    }

    /// What `e` brings into scope goes out of it where `e` ends.
    fn expr(&mut self, e: ExprId) {
        if self.gives_out() {
            return;
        }
        let (cst, outside) = (self.cst, self.open.len());
        match cst.expr(e) {
            Expr::Seq(items) => items.iter().for_each(|it| self.item(it)),
            Expr::Lam { binders, body, .. } => {
                binders.iter().for_each(|b| self.lam_binder(b, None));
                self.expr(*body);
            }
            Expr::Let {
                lhs, ty, val, body, ..
            } => {
                self.let_head(lhs, *ty, *val);
                self.expr(*body);
            }
            Expr::Unfold { names, body, .. } => {
                names.iter().for_each(|&t| self.definition_named(t));
                self.expr(*body);
            }
            Expr::Do(block) => {
                let (last, others) = block.items.split_last().expect("a block has a statement");
                let around = self.around_the_do.replace(outside);
                others.iter().for_each(|s| self.stmt(s, true, outside));
                self.stmt(last, false, outside);
                self.around_the_do = around;
            }
            Expr::Pi { binders, cod, .. } => {
                for b in binders {
                    match b {
                        cst::Binder::Typed(g) | cst::Binder::Implicit(g) => self.group(g, g.close),
                        cst::Binder::Cof { cof, .. } => _ = self.cof(cof),
                    }
                }
                self.expr(*cod);
            }
            Expr::Arrow { dom, cod, .. } => self.exprs(&[*dom, *cod]),
        }
        self.leave(outside, self.last(e));
    }

    /// A statement of a `do` block. `goes_on`: another comes after it. `outside`: how many binders are in scope where the block begins.
    fn stmt(&mut self, s: &cst::Stmt, goes_on: bool, outside: usize) {
        match s {
            cst::Stmt::Bind { binder, arrow, val } => {
                self.mention(DO_BIND, self.toks.span(*arrow), MentionKind::Name, outside);
                self.expr(*val);
                self.lam_binder(binder, Some(self.last(*val)));
            }
            cst::Stmt::Let { lhs, ty, val, .. } => self.let_head(lhs, *ty, *val),
            cst::Stmt::Expr(e) => {
                if goes_on {
                    let at = self.cst.expr_span(self.toks, *e);
                    self.mention(DO_THEN, at, MentionKind::Name, outside);
                }
                self.expr(*e);
            }
        }
    }

    /// `lhs : ty = val`, whose names come into scope after `val`.
    fn let_head(&mut self, lhs: &cst::LetLhs, ty: Option<(TokIx, ExprId)>, val: ExprId) {
        self.exprs(ty.map(|(_, ty)| ty).as_slice());
        self.expr(val);
        match lhs {
            cst::LetLhs::Name(t) | cst::LetLhs::Instance(t) => self.bind(*t, self.last(val), false),
            cst::LetLhs::Tuple { elems, .. } => self.patterns(elems, self.last(val), false),
            cst::LetLhs::Record { fields, .. } => {
                (fields.iter()).for_each(|f| self.pattern(f.val, self.last(val), false));
            }
        }
    }

    /// `(x y : A)`: `A` is read under none of the names, which come into scope after `after`.
    fn group(&mut self, group: &cst::TypedBinder, after: TokIx) {
        self.expr(group.ty);
        (group.names.iter()).for_each(|&t| self.bind(t, after, false));
    }

    /// A binder of a λ, whose names come into scope after it; or of a `←`, where they do so after `after`.
    fn lam_binder(&mut self, b: &cst::LamBinder, after: Option<TokIx>) {
        let after = |own: TokIx| after.unwrap_or(own);
        match b {
            cst::LamBinder::Name(t) => self.bind(*t, after(*t), false),
            cst::LamBinder::Underscore(_) => {}
            cst::LamBinder::Implicit {
