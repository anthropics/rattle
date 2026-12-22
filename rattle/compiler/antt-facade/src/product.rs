


























                .map_or("", |name| tokens.text(file, name))
                .to_string(),
                _ => vec!["_"],
                LamBinder::Name(name) => vec![spelling(name)],
                LamBinder::Typed(typed) => typed.names.iter().map(spelling).collect(),
            .any(|(at, bound)| *bound == name && *at != position)
            .iter()
            bytes: in_term(file, span(first).start)..in_term(file, span(last).end),
            found.extend(names.map(String::from).enumerate());
            head: head(&tree, items)
            let names = binders.iter().flat_map(|binder| match binder {
            tree.item_toks(items.first()?).0,
            tree.item_toks(items.last()?).1,
            });
        && !inner.iter().any(|item| matches!(item, Item::Times(_)))
        && let Expr::Seq(inner) = tree.expr(*inner)
        &self.factors[index].head
        &self.variable
        );
        .any(|item| matches!(item, Item::SigmaBinder { .. }))
        .iter()
        [Item::Name(name), ..] => Some(*name),
        _ => None,
        binders
        factors,
        factors.push(Factor {
        if let Expr::Lam { binders, .. } = expr {
        items = inner;
        let (first, last) = (
        let binders = lambda_binders(&file, stack).unwrap_or_default();
        let file = as_file(text);
        on_large_stack(move |stack| read(&file, stack).unwrap_or_default())
        return false;
        return None;
        return None;
        return None;
        return None;
        return None;
        self.factors.len()
        self.factors[index].bytes.end
        self.factors[index].bytes.start
        variable: tokens.text(file, *variable).to_string(),
        }
        });
    // A later factor could mention such a binder.
    // This only saves parsing. A pattern counts as `_`.
    /// The name that it starts with, or else empty.
    before.filter(|byte| *byte != b'\n').count()
    bytes: Range<usize>,
    else {
    factors: Vec<Factor>,
    for expr in tree.exprs() {
    for items in items.split(|item| matches!(item, Item::Times(_))) {
    format!("{PREFIX}{}", term.replace('\n', "\n "))
    head: String,
    if items
    if name != "_" && !may_spell(text, name) {
    let ([LamBinder::Name(variable)], Expr::Seq(items)) = (binders.as_slice(), tree.expr(*body))
    let [only] = tree.file[..] else {
    let before = file.bytes().take(offset as usize).skip(PREFIX.len());
    let Decl::Def { body, wh: None, .. } = tree.decl(only) else {
    let Expr::Lam { binders, body, .. } = tree.expr(*body) else {
    let file = as_file(text);
    let mut factors = Vec::new();
    let mut found = Vec::new();
    let name = name.to_string();
    let span = |token: TokIx| tokens.toks[token.0 as usize].span;
    let spelling = |token: &TokIx| tokens.text(file, *token);
    let tokens = layout(file, lex(file).ok()?).ok()?;
    let tokens = layout(file, lex(file).ok()?).ok()?;
    let tree = parse(file, &tokens, stack).ok()?;
    let tree = parse(file, &tokens, stack).ok()?;
    match items {
    on_large_stack(move |stack| {
    pub fn count(&self) -> usize {
    pub fn end(&self, index: usize) -> usize {
    pub fn head(&self, index: usize) -> &str {
    pub fn new(text: &str) -> Product {
    pub fn start(&self, index: usize) -> usize {
    pub fn variable(&self) -> &str {
    Some(found)
    Some(Product {
    term.contains(part) || term.contains(ESCAPE_OPEN)
    variable: String,
    while let [Item::Paren { inner, .. }] = items
    {
    {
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
    })
    };
    };
    };
    };
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The form of a term, from antt's parser alone.
/// antt's parser reads only files, so a term is read as a definition's body. Each line gains a space,
/// Each name that a λ binds, with its position there.
/// other operators it has. A text of another form has no factors.
/// record and implicit binders. It reads the text as a snippet at column 0, and finds no binders if
/// since one at column 0 would start another definition.
/// that doesn't parse.
/// The parts of `λ variable. A × B × ..`. The body is split at each outermost `×`, whatever
/// Where in the term an offset in that file is.
/// Whether a name in the term may have this in it. One with an escape isn't spelled as it is written.
/// Whether some λ in a term has this name at any other position among its binders. It skips tuple,
const PREFIX: &str = "it =\n ";
fn head<'c>(tree: &'c Cst, mut items: &'c [Item]) -> Option<TokIx> {
fn in_term(file: &str, offset: u32) -> usize {
fn lambda_binders(file: &str, stack: StackBudget) -> Option<Vec<(usize, String)>> {
fn read(file: &str, stack: StackBudget) -> Option<Product> {
impl Product {
pub fn binds_elsewhere(text: &str, name: &str, position: usize) -> bool {
pub struct Product {
pub(crate) fn as_file(term: &str) -> String {
pub(crate) fn may_spell(term: &str, part: &str) -> bool {
struct Factor {
use antt_elab::cst::Cst;
use antt_elab::cst::Decl;
use antt_elab::cst::Expr;
use antt_elab::cst::Item;
use antt_elab::cst::LamBinder;
use antt_elab::layout::layout;
use antt_elab::parse::parse;
use antt_elab::token::ESCAPE_OPEN;
use antt_elab::token::lex;
use antt_elab::token::TokIx;
use antt_terms::StackBudget;
use crate::stacks::on_large_stack;
use std::ops::Range;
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
