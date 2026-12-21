



























                        _ => return None,
                        _ => return None,
                        arguments.push(atom)
                        Binder::Typed(typed) => names.extend(&typed.names),
                        LamBinder::Name(name) | LamBinder::Underscore(name) => names.push(name),
                        LamBinder::Typed(typed) => names.extend(&typed.names),
                    [first, ..] if fields.is_empty() && !self.may_be_operator(first) => {
                    [Item::Levels { .. }] => {}
                    [Item::Times(_) | Item::NamedArg { .. }, ..] => return None,
                    _ => return None,
                    _ => return None,
                    arguments.into_iter().map(Unread::Items),
                    arguments.reverse();
                    Expr::Seq(inner) => items = inner,
                    Kind::Applied,
                    match binder {
                    match binder {
                    part,
                    return Some((format!("{}{fields}", self.spelling(*name)), arguments));
                    }
                    }
                    }
                (Kind::Lambda, body)
                (Kind::Pi, cod)
                (Kind::Pi, cod)
                );
                _ => return None,
                fields = format!(".{}{fields}", field.trim_start_matches('.'));
                for binder in binders {
                for binder in binders {
                Item::Name(name) | Item::QName(name) if !self.may_be_operator(head) => {
                Item::Paren { inner, .. } => match self.tree.expr(*inner) {
                let field = self.spelling(self.tree.item_toks(projection).0);
                match atom {
                names.push(arrow);
                self.fill(
                self.fill(part, Kind::Variable, []);
                self.nodes[part].first = depth;
                self.nodes[part].name = name;
                }
                }
                }
                }
                },
            && !["⊤", "⊥", "[]"].contains(&last)
            // No name is spelled like the arrow, so that binds none.
            _ => return None,
            Expr::Arrow { arrow, cod, .. } => {
            Expr::Lam { binders, body, .. } => {
            Expr::Pi { binders, cod, .. } => {
            Expr::Seq(items) => return self.read_items(part, items),
            for atom in atoms.rev() {
            for projection in projections.iter().rev() {
            let (head, projections) = atoms.next()?.split_first()?;
            let cases = cases.cases.iter();
            let cases = cases.flat_map(|it| [Unread::Expr(it.lhs), Unread::Body(it)]);
            let child = self.add_child(part);
            let matched = Unread::Expr((*scrut)?);
            let mut atoms = items.chunk_by(|_, next| matches!(next, Item::Proj(_)));
            let sides = [&items[..times], &items[times + 1..]];
            match head {
            None => {
            part = self.add_child(part);
            return matches!(item, Item::SigmaBinder { .. } | Item::Sys(_));
            return None;
            return Some(());
            return Some(());
            return Some(());
            self.defer(child, unread);
            self.defer(part, Unread::Expr(*inner));
            self.fill(part, Kind::Cases, [matched].into_iter().chain(cases));
            self.fill(part, Kind::Product, sides.map(Unread::Items));
            self.nodes[part].kind = kind;
            self.scope.push(self.spelling(*name));
            self.scope.push(self.spelling(TokIx(token)));
            Some(_) => return None,
            Some(depth) if name == root && arguments.is_empty() => {
            Unread::Body(case) => reader.read_body(part, case),
            Unread::Expr(expr) => reader.read_expr(part, expr),
            Unread::Items(items) => reader.read_items(part, items),
            }
            }
            }
            }
            }
            }
            }
            }
        !last.starts_with(|it: char| it.is_alphanumeric() || matches!(it, '_' | '$'))
        &self.0[part].name
        child
        file,
        for name in names {
        for token in first.0..=last.0 {
        for unread in children {
        if items.iter().any(|item| self.may_be_operator(item)) {
        if let [Item::Elim { scrut, cases, .. }] = items {
        if let [Item::Paren { inner, .. } | Item::Tail(inner)] = items {
        if let Some(times) = items.iter().position(|it| matches!(it, Item::Times(_))) {
        let (first, last) = self.tree.expr_toks(case.lhs);
        let (Item::Name(name) | Item::QName(name)) = item else {
        let (kind, body) = match self.tree.expr(expr) {
        let (mut fields, mut arguments) = (String::new(), Vec::new());
        let (name, arguments) = self.application(items)?;
        let child = self.nodes.len();
        let file = as_file(text);
        let last = self.spelling(*name).rsplit('.').next().unwrap_or("");
        let mut names = Vec::new();
        let parent = &mut self.nodes[part];
        let root = name.split('.').next()?;
        loop {
        match self.scope.iter().rposition(|it| *it == root) {
        match unread {
        nodes: vec![Node::default()],
        on_large_stack(move |stack| read(&file, stack).unwrap_or_default())
        parent.count += 1;
        parent.first = child - parent.count;
        pending: vec![(0, 0, Unread::Expr(*body))],
        reader.scope.truncate(depth);
        return None;
        return None;
        scope: Vec::new(),
        self.0.len()
        self.0[part].count as u32
        self.0[part].first as u32
        self.0[part].kind as u32
        self.defer(part, Unread::Expr(*body));
        self.nodes.push(Node::default());
        self.nodes[part].kind = kind;
        self.pending.push((part, self.scope.len(), unread));
        self.read_expr(part, case.body)
        self.tokens.text(self.file, token)
        Some(())
        Some(())
        tokens: &tokens,
        tree: &tree,
        }
        }
        }
        }
        }
        }
        }
        }
        }
        };
        };
        };
    #[default]
    /// A name that it does.
    /// A name that the term doesn't bind, with any arguments as its children.
    /// Each has its part, and the length of its scope.
    /// It reads the text as a snippet at column 0, and has no parts if that doesn't parse.
    /// Its first child. For a variable, how many binders are outside its own.
    /// Its position in `Kind`.
    /// Only the scope says which names are operators, so any symbol but these constants may be one.
    /// Only the scope says which of a pattern's names are constructors, so each token counts as a binder.
    /// The name at the head, with its fields, and each argument. It reads `((m).f a) b` as `m.f a b`.
    /// These two have one binder each, and their child is under it.
    /// What is matched, and then each case's pattern and body.
    Applied,
    Body(&'a Case),
    Cases,
    count: usize,
    Expr(ExprId),
    file: &'a str,
    first: usize,
    fn add_child(&mut self, part: usize) -> usize {
    fn application(&self, mut items: &'a [Item]) -> Option<(String, Vec<&'a [Item]>)> {
    fn defer(&mut self, part: usize, unread: Unread<'a>) {
    fn fill(&mut self, part: usize, kind: Kind, children: impl IntoIterator<Item = Unread<'a>>) {
    fn may_be_operator(&self, item: &Item) -> bool {
    fn read_body(&mut self, part: usize, case: &Case) -> Option<()> {
    fn read_expr(&mut self, mut part: usize, expr: ExprId) -> Option<()> {
    fn read_items(&mut self, part: usize, items: &'a [Item]) -> Option<()> {
    fn spelling(&self, token: TokIx) -> &'a str {
    Items(&'a [Item]),
    kind: Kind,
    Lambda,
    let [only] = tree.file[..] else {
    let Decl::Def { body, wh: None, .. } = tree.decl(only) else {
    let mut reader = Reader {
    let tokens = layout(file, lex(file).ok()?).ok()?;
    let tree = parse(file, &tokens, stack).ok()?;
    name: String,
    nodes: Vec<Node>,
    Other,
    pending: Vec<(usize, usize, Unread<'a>)>,
    Pi,
    Product,
    pub fn child_count(&self, part: usize) -> u32 {
    pub fn count(&self) -> usize {
    pub fn first(&self, part: usize) -> u32 {
    pub fn kind(&self, part: usize) -> u32 {
    pub fn name(&self, part: usize) -> &str {
    pub fn new(text: &str) -> Parsed {
    scope: Vec<&'a str>,
    Some(Parsed(reader.nodes))
    tokens: &'a Tokens,
    tree: &'a Cst,
    Variable,
    while let Some((part, depth, unread)) = reader.pending.pop() {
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
    };
    };
    };
#[derive(Clone, Copy, Debug, Default, PartialEq)]
#[derive(Debug, Default, PartialEq)]
#[derive(Debug, Default, PartialEq)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A term's outer forms, from antt's parser alone. Layout, comments, parentheses, level arguments and
//! the names of binders leave no trace.
/// A method that gives `None` leaves its part as `Other`.
/// Its parts are numbered. The whole is 0, and a part's children are in a row after it.
enum Kind {
enum Unread<'a> {
fn read(file: &str, stack: StackBudget) -> Option<Parsed> {
impl Parsed {
impl<'a> Reader<'a> {
pub struct Parsed(Vec<Node>);
struct Node {
struct Reader<'a> {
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
use antt_elab::token::lex;
use antt_elab::token::Tokens;
use antt_elab::token::TokIx;
use antt_terms::StackBudget;
use crate::product::as_file;
use crate::stacks::on_large_stack;
}
}
}
}
}
}
}
