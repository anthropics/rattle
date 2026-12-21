// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The tokens that a text does not need (spec §7.5): parentheses round a λ, a `let`, an `unfold` or a `do` block that ends its term, round a whole term, a list or one word, and doubled ones; and
//! what [`super::binders`] finds.

use super::binders::no_comment_between;
use crate::cst::{
    Binder, ConDecl, Cst, Decl, Expr, ExprId, FieldDecl, Item, LamBinder, Stmt, TypedBinder,
};
use crate::hash::{Map, Set, TextSet};
use crate::session::operators::{Operator, may_begin_one};
use crate::token::{Rw, TokIx, TokKind, Token, Tokens, Trivium};
use antt_text::atoms;

/// `toks` without those tokens, and its tree. `None`: nothing was removed.
pub(crate) fn without_the_needless(
    src: &str,
    toks: &Tokens,
    (cst, brought): (&Cst, &[Operator]),
    stack: antt_terms::StackBudget,
) -> Option<(Tokens, Cst)> {
    let words = Words::of(src, toks, cst);
    let mut done: Option<(Tokens, Cst)> = None;
    // (what goes can leave more to go)
    loop {
        let (toks, cst) = done.as_ref().map_or((toks, cst), |it| (&it.0, &it.1));
        let mut goes = needless(src, toks, (cst, brought), &words);
        if !goes.contains(&true) {
            goes = super::binders::needless(src, toks, cst, &words.tactics);
        }
        let fewer = goes.contains(&true).then(|| without(toks, &goes));
        // (a round whose result does not parse is dropped)
        match fewer.and_then(|it| Some((crate::parse::parse(src, &it, stack).ok()?, it))) {
            Some((tree, fewer)) => done = Some((fewer, tree)),
            None => return done,
        }
    }
}

/// What the text alone tells of a name that stands in parentheses.
pub(super) struct Words<'s> {
    /// It may be a part of an operator or a word of a tactic's call, which parentheses turn into a plain name. `None`: any name may, since a glob or an `open … use *` brings operators unseen.
    pub reserved: Option<TextSet<&'s str>>,
    /// It may be a tactic, which at the head of an application would take what follows it.
    pub imported: TextSet<&'s str>,
    /// the prelude's tactics, also under the names that the file gives them
    tactics: TextSet<&'s str>,
}

impl<'s> Words<'s> {
    pub(super) fn of(src: &'s str, toks: &'s Tokens, cst: &Cst) -> Words<'s> {
        let names = (0..toks.len() as u32).map(|k| toks.text(src, TokIx(k)));
        let names = names.chain(crate::session::PRIM_SRC.split_whitespace());
        let operators = (names.flat_map(|it| it.split('.'))).filter(|it| atoms::has_a_hole(it));
        let mut reserved: TextSet<&str> = operators.flat_map(atoms::atoms).collect();
        let mut tactics = TextSet::default();
        for (name, tactic) in crate::session::prim_tactics() {
            let places = tactic.shapes().iter().flat_map(|shape| shape.places);
            reserved.extend(places.filter_map(|place| match place {
                crate::tactic::Place::Word(word) => Some(*word),
                _ => None,
            }));
            reserved.extend(tactic.options().iter().map(|it| it.word));
            tactics.insert(name);
        }
        let leaves = [cst.uses(), cst.uses_in_the_body()].concat();
        let last = |t| toks.text(src, t).rsplit('.').next().expect("a name");
        let renamed = leaves.iter().filter(|it| tactics.contains(last(it.path)));
        let renamed = Vec::from_iter(renamed.map(|it| last(it.local())));
        tactics.extend(renamed);
        let a_star = (toks.toks.windows(2))
            .any(|it| it[0].kind == TokKind::Rw(Rw::Use) && it[1].span.text(src) == "*");
        let unseen = a_star || leaves.iter().any(|it| it.glob(src, toks));
        Words {
            reserved: (!unseen).then_some(reserved),
            imported: leaves.iter().map(|it| last(it.local())).collect(),
            tactics,
        }
    }

    /// Whether a list of so many `elements` means the same without the parentheses that are the `k`th of `items`. `whole`: those stand where the grammar reads a whole term.
    pub(super) fn bare_list(
        &self,
        (src, toks, cst): (&str, &Tokens, &Cst),
        (items, k, whole): (&[Item], usize, bool),
        elements: usize,
    ) -> bool {
        let text = |it: &Item| toks.text(src, cst.item_toks(it).0);
        let a_tactic = |it| (self.tactics).contains(text(it).rsplit('.').next().expect("a name"));
        let (open, close) = cst.item_toks(&items[k]);
        let beside = |t: u32, word| toks.kind(TokIx(t)) == TokKind::Rw(word);
        // (a list of one can be a face where a binder can stand)
        let no_face = match k {
            0 => whole && items.len() == 1 && !beside(open.0 - 1, Rw::Colon),
            _ => match (&items[0], inside(cst, &items[0])) {
                (Item::Name(_) | Item::QName(_), _) => true,
                (_, word @ Item::Name(_)) => self.may_stand_bare((word, text(word)), false, None),
                _ => false,
            },
        };
        let held = |it: &Item| matches!(it, Item::Proj(_) | Item::Levels { .. }) || text(it) == "←";
        (elements > 1 || no_face && !beside(close.0 + 1, Rw::Arrow))
            && !items.get(k + 1).is_some_and(held)
            && !items[..k].iter().any(a_tactic)
    }

    fn may_be_a_tactic(&self, name: &str) -> bool {
        let last = name.rsplit('.').next().expect("a name");
        last != name || self.imported.contains(name) || self.tactics.contains(name)
    }

    /// Whether `word` means the same without parentheses. `ends`: nothing follows that a tactic could take. `before`: the item in front of it, with its first token.
    fn may_stand_bare(
        &self,
        (word, text): (&Item, &str),
        ends: bool,
        before: Option<(&Item, &str)>,
    ) -> bool {
        let reserved = |it| (self.reserved.as_ref()).is_none_or(|set| set.contains(it));
        let plain = |name| !atoms::has_a_hole(name) && !reserved(name) && name != "←";
        let an_argument = before.is_some_and(|(it, first)| match it {
            Item::Name(_) => plain(first),
            Item::Times(_) | Item::SigmaBinder { .. } | Item::Sys(_) => false,
            _ => true,
        });
        match word {
            Item::Name(_) => {
                let takes = self.imported.contains(text) || self.tactics.contains(text);
                plain(text) && (ends || an_argument || !takes)
            }
            Item::QName(_) => (ends || an_argument) && !atoms::has_a_hole(text),
            // (behind an option's word it would be the option's number)
            Item::Numeral(_) => !before.is_some_and(|it| reserved(it.1)),
            Item::Text(_) | Item::Underscore(_) | Item::I(_) | Item::F(_) => true,
            Item::Syntax { .. } => true,
            _ => false,
        }
    }
}

/// The terms that stand where the grammar reads a whole term, each with whether it may be an arrow there. (In a pattern `(x → h)` is no arrow.)
pub(super) fn whole_terms(cst: &Cst) -> Map<ExprId, bool> {
    let mut whole = Map::default();
    let typed = |all: &mut dyn Iterator<Item = &TypedBinder>, whole: &mut Map<_, _>| {
        whole.extend(all.map(|it| (it.ty, true)));
    };
    fn of_a_telescope(it: &Binder) -> Option<&TypedBinder> {
        match it {
            Binder::Typed(it) | Binder::Implicit(it) => Some(it),
            Binder::Cof { .. } => None,
        }
    }
    for d in &cst.decls {
        match d {
            Decl::Sig { ty: it, .. } | Decl::Def { body: it, .. } => _ = whole.insert(*it, true),
            Decl::Data(data) => {
                typed(
                    &mut data.params.iter().filter_map(of_a_telescope),
                    &mut whole,
                );
                whole.extend(data.cons.items.iter().filter_map(|it| match it {
                    ConDecl::Con { ty, .. } => Some((*ty, true)),
                    ConDecl::Fixity(_) => None,
                }));
                whole.insert(data.ty, true);
            }
            Decl::Record(record) => {
                typed(
                    &mut record.params.iter().filter_map(of_a_telescope),
                    &mut whole,
                );
                whole.extend(record.fields.items.iter().filter_map(|it| match it {
                    FieldDecl::Field { ty, .. } => Some((*ty, true)),
                    FieldDecl::Fixity(_) => None,
                }));
                whole.insert(record.ty, true);
            }
            Decl::Module { params, .. } => {
                typed(&mut params.iter().filter_map(of_a_telescope), &mut whole)
            }
            _ => {}
        }
    }
    for term in cst.exprs() {
        let mut terms = Vec::new();
        match term {
            Expr::Lam { binders, body, .. } => {
                terms.push(*body);
                terms.extend(binders.iter().filter_map(|it| match it {
                    LamBinder::Typed(it) => Some(it.ty),
                    _ => None,
                }));
            }
            Expr::Let { ty, val, body, .. } => {
                terms.extend([*val, *body].into_iter().chain(ty.map(|it| it.1)))
            }
            Expr::Unfold { body, .. } | Expr::Arrow { cod: body, .. } => terms.push(*body),
            Expr::Pi { binders, cod, .. } => {
                terms.push(*cod);
                terms.extend(binders.iter().filter_map(of_a_telescope).map(|it| it.ty));
            }
            Expr::Do(block) => terms.extend(block.items.iter().flat_map(|it| match it {
                Stmt::Bind { val, .. } | Stmt::Expr(val) => vec![*val],
                Stmt::Let { ty, val, .. } => {
                    Vec::from_iter(ty.map(|it| it.1).into_iter().chain([*val]))
                }
            })),
            Expr::Seq(items) => {
                for item in items {
                    match item {
                        Item::Tuple { elems, .. } | Item::List { elems, .. } => {
                            whole.extend(elems.iter().map(|it| (*it, false)))
                        }
                        Item::NamedArg { val, .. } => _ = whole.insert(*val, false),
                        Item::RecordLit { fields, .. } | Item::RecordUpdate { fields, .. } => {
                            whole.extend(fields.iter().map(|it| (it.val, false)))
                        }
                        Item::RecTy { fields, .. } => terms.extend(fields.iter().map(|it| it.val)),
                        Item::SigmaBinder { binder, .. } => terms.push(binder.ty),
                        Item::Sys(sys) => terms.extend(sys.faces.iter().map(|it| it.body)),
                        Item::Coe { line, .. } => terms.push(line.body),
                        Item::Hcom { tubes, .. } => {
                            terms.extend(tubes.tubes.iter().map(|it| it.body))
                        }
                        Item::Com { line, tubes, .. } => {
                            terms.extend(tubes.tubes.iter().map(|it| it.body).chain([line.body]))
                        }
                        Item::Elim { cases, .. } => {
                            terms.extend(cases.cases.iter().map(|it| it.body));
                            whole.extend(cases.cases.iter().map(|it| (it.lhs, false)));
                        }
                        _ => {}
                    }
                }
            }
        }
