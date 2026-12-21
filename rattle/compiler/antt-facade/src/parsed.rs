// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A term's outer forms, from antt's parser alone. Layout, comments, parentheses, level arguments and
//! the names of binders leave no trace.

use antt_elab::cst::Binder;
use antt_elab::cst::Case;
use antt_elab::cst::Cst;
use antt_elab::cst::Decl;
use antt_elab::cst::Expr;
use antt_elab::cst::ExprId;
use antt_elab::cst::Item;
use antt_elab::cst::LamBinder;
use antt_elab::layout::layout;
use antt_elab::parse::parse;
use antt_elab::token::TokIx;
use antt_elab::token::Tokens;
use antt_elab::token::lex;
use antt_terms::StackBudget;

use crate::product::as_file;
use crate::stacks::on_large_stack;

/// Its parts are numbered. The whole is 0, and a part's children are in a row after it.
#[derive(Debug, Default, PartialEq)]
pub struct Parsed(Vec<Node>);

#[derive(Clone, Copy, Debug, Default, PartialEq)]
enum Kind {
    #[default]
    Other,
    /// A name that the term doesn't bind, with any arguments as its children.
    Applied,
    /// A name that it does.
    Variable,
    /// These two have one binder each, and their child is under it.
    Lambda,
    Pi,
    Product,
    /// What is matched, and then each case's pattern and body.
    Cases,
}

#[derive(Debug, Default, PartialEq)]
struct Node {
    kind: Kind,
    name: String,
    first: usize,
    count: usize,
}

impl Parsed {
    /// It reads the text as a snippet at column 0, and has no parts if that doesn't parse.
    pub fn new(text: &str) -> Parsed {
        let file = as_file(text);
        on_large_stack(move |stack| read(&file, stack).unwrap_or_default())
    }

    pub fn count(&self) -> usize {
        self.0.len()
    }

    /// Its position in `Kind`.
    pub fn kind(&self, part: usize) -> u32 {
        self.0[part].kind as u32
    }

    pub fn name(&self, part: usize) -> &str {
        &self.0[part].name
    }

    /// Its first child. For a variable, how many binders are outside its own.
    pub fn first(&self, part: usize) -> u32 {
        self.0[part].first as u32
    }

    pub fn child_count(&self, part: usize) -> u32 {
        self.0[part].count as u32
    }
}

fn read(file: &str, stack: StackBudget) -> Option<Parsed> {
    let tokens = layout(file, lex(file).ok()?).ok()?;
    let tree = parse(file, &tokens, stack).ok()?;
    let [only] = tree.file[..] else {
        return None;
    };
    let Decl::Def { body, wh: None, .. } = tree.decl(only) else {
        return None;
    };

    let mut reader = Reader {
        file,
        tokens: &tokens,
        tree: &tree,
        nodes: vec![Node::default()],
        scope: Vec::new(),
        pending: vec![(0, 0, Unread::Expr(*body))],
    };
    while let Some((part, depth, unread)) = reader.pending.pop() {
        reader.scope.truncate(depth);
        match unread {
            Unread::Expr(expr) => reader.read_expr(part, expr),
            Unread::Items(items) => reader.read_items(part, items),
            Unread::Body(case) => reader.read_body(part, case),
        };
    }
    Some(Parsed(reader.nodes))
}

enum Unread<'a> {
    Expr(ExprId),
    Items(&'a [Item]),
    Body(&'a Case),
}

struct Reader<'a> {
    file: &'a str,
    tokens: &'a Tokens,
    tree: &'a Cst,
    nodes: Vec<Node>,
    scope: Vec<&'a str>,
    /// Each has its part, and the length of its scope.
    pending: Vec<(usize, usize, Unread<'a>)>,
}

/// A method that gives `None` leaves its part as `Other`.
impl<'a> Reader<'a> {
    fn read_expr(&mut self, mut part: usize, expr: ExprId) -> Option<()> {
        let mut names = Vec::new();
        let (kind, body) = match self.tree.expr(expr) {
            Expr::Seq(items) => return self.read_items(part, items),
            Expr::Lam { binders, body, .. } => {
                for binder in binders {
                    match binder {
                        LamBinder::Name(name) | LamBinder::Underscore(name) => names.push(name),
                        LamBinder::Typed(typed) => names.extend(&typed.names),
                        _ => return None,
                    }
                }
                (Kind::Lambda, body)
            }
            Expr::Pi { binders, cod, .. } => {
                for binder in binders {
