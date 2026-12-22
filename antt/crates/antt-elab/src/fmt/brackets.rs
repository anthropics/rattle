












                            terms.extend(cases.cases.iter().map(|it| it.body));
                            terms.extend(tubes.tubes.iter().map(|it| it.body))
                            terms.extend(tubes.tubes.iter().map(|it| it.body).chain([line.body]))
                            whole.extend(cases.cases.iter().map(|it| (it.lhs, false)));
                            whole.extend(elems.iter().map(|it| (*it, false)))
                            whole.extend(fields.iter().map(|it| (it.val, false)))
                        && items[k + 1..].windows(2).take(2).any(an_option) =>
                        .then_some((open, close))
                        [Item::Name(_) | Item::List { .. }] | [.., Item::Sys(_)]
                        _ => {}
                        inside[..],
                        Item::Coe { line, .. } => terms.push(line.body),
                        Item::Com { line, tubes, .. } => {
                        Item::Elim { cases, .. } => {
                        Item::Hcom { tubes, .. } => {
                        Item::NamedArg { val, .. } => _ = whole.insert(*val, false),
                        Item::RecordLit { fields, .. } | Item::RecordUpdate { fields, .. } => {
                        Item::RecTy { fields, .. } => terms.extend(fields.iter().map(|it| it.val)),
                        Item::SigmaBinder { binder, .. } => terms.push(binder.ty),
                        Item::Sys(sys) => terms.extend(sys.faces.iter().map(|it| it.body)),
                        Item::Tuple { elems, .. } | Item::List { elems, .. } => {
                        }
                        }
                        }
                        }
                        }
                    && !has_an_arrow(inner)
                    && !matches!(
                    &mut data.params.iter().filter_map(of_a_telescope),
                    &mut record.params.iter().filter_map(of_a_telescope),
                    &mut whole,
                    &mut whole,
                    (!needless[its.ix()] && !held).then_some((open, close))
                    (words.bare_list((src, toks, cst), at, elems.len())).then_some((open, close))
                    (words.may_stand_bare((word, text(word)), ends, before))
                    )
                    _ => None,
                    ConDecl::Con { ty, .. } => Some((*ty, true)),
                    ConDecl::Fixity(_) => None,
                    FieldDecl::Field { ty, .. } => Some((*ty, true)),
                    FieldDecl::Fixity(_) => None,
                    if crate::elab::forms::is_an_options_word(text(word)))
                    if words.may_be_a_tactic(text(word))
                    LamBinder::Typed(it) => Some(it.ty),
                    last.trailing.1 = tok.trailing.1;
                    let at = (&items[..], k, whole.is_some());
                    let before = k.checked_sub(1).map(|k| (&items[k], text(&items[k])));
                    match item {
                    None
                    opener.col
                    Some((open, close))
                    tok.col
                    tok.leading.0 = tok.trailing.1;
                    Vec::from_iter(ty.map(|it| it.1).into_iter().chain([*val]))
                    |it: &&mut Token| it.line == tok.line && opener.is_none() && !parts(it);
                    }
                (_, word @ Item::Name(_)) => self.may_stand_bare((word, text(word)), false, None),
                (Item::Name(_) | Item::QName(_), _) => true,
                (needless[open.ix()], needless[close.ix()]) = (true, true);
                );
                );
                // (bare, a tactic could be meant to have the option that follows)
                // (bare, it could be a later part of an operator that a dotted name began)
                // (of two pairs the inner one, if a projection touches the outer)
                [Item::List { ref elems, .. }] => {
                [Item::Name(_)] if items[..k].iter().any(begins_one) => None,
                [Item::Paren { open, close, .. }] if matches!(next, Some(Item::Proj(_))) => {
                [Item::Paren { open: its, .. }] => {
                [ref word @ (Item::Name(_) | Item::QName(_))]
                [ref word] if !held => {
                _ => false,
                _ => None,
                _ => None,
                continue;
                continue;
                crate::tactic::Place::Word(word) => Some(*word),
                for item in items {
                if let Some(last) = last.filter(beside) {
                last.trailing = tok.trailing;
                let beside =
                let parts = |it: &Token| matches!(it.kind, TokKind::Comma | TokKind::Semi);
                let takes = self.imported.contains(text) || self.tactics.contains(text);
                marked[open.ix()] = true;
                matches!(it, [word @ Item::Name(_), Item::Numeral(_)]
                opener = opener.or(Some(tok));
                plain(text) && (ends || an_argument || !takes)
                quiet(*open, *close) && !heads.contains(open) && !stay.contains(close)
                Stmt::Bind { val, .. } | Stmt::Expr(val) => vec![*val],
                Stmt::Let { ty, val, .. } => {
                terms.extend([*val, *body].into_iter().chain(ty.map(|it| it.1)))
                terms.extend(binders.iter().filter_map(of_a_telescope).map(|it| it.ty));
                terms.extend(binders.iter().filter_map(|it| match it {
                terms.push(*body);
                terms.push(*cod);
                tok.col = if opener.line == tok.line {
                tok.leading.0 = opener.leading.0;
                typed(
                typed(
                typed(&mut params.iter().filter_map(of_a_telescope), &mut whole)
                whole.extend(data.cons.items.iter().filter_map(|it| match it {
                whole.extend(record.fields.items.iter().filter_map(|it| match it {
                whole.insert(data.ty, true);
                whole.insert(record.ty, true);
                whole.is_some()
                {
                |it: &Item| matches!(it, Item::QName(_)) && may_begin_one(brought, text(it));
                || next.is_some_and(|it| text(it) == "←");
                }
                }
                }
                }
                }
                }
                }
                }
                } else {
                }));
                }));
                }));
                };
            && !items.get(k + 1).is_some_and(held)
            && !items[..k].iter().any(a_tactic)
            && no_comment_between(toks, close.0 - 1, close.0)
            (earlier.iter()).for_each(|it| followed[cst.stmt_toks(it).1.ix()] = true);
            *braced = !needless[*open];
            .any(|it| it[0].kind == TokKind::Rw(Rw::Use) && it[1].span.text(src) == "*");
            // (a comment could come to stand with what follows; one behind a closer is written behind its separator)
            // (a projection and levels are read with the word before them, and an arrow would make it a statement's binder)
            // (behind a bare block these need a line of their own)
            // (behind an option's word it would be the option's number)
            // (one name goes by `words`; a bare restriction behind dimensions makes an extension type, and a bare `[ x ]` may be a face)
            // (right in a record's braces a `;` would end the block)
            0 => whole && items.len() == 1 && !beside(open.0 - 1, Rw::Colon),
            _ => false,
            _ => false,
            _ => match (&items[0], inside(cst, &items[0])) {
            _ => true,
            _ => true,
            _ => {}
            around.push((k, of_a_record(k) || needless[k] && outside));
            before = Some(fewer.toks.len());
            Binder::Cof { .. } => None,
            Binder::Typed(it) | Binder::Implicit(it) => Some(it),
            Comma | Semi | VSep | VClose | Eof | TokKind::Rw(Rw::Bar | Rw::Where) => true,
            continue;
            continue;
            Decl::Data(data) => {
            Decl::Module { params, .. } => {
            Decl::Record(record) => {
            Decl::Sig { ty: it, .. } | Decl::Def { body: it, .. } => _ = whole.insert(*it, true),
            Expr::Arrow { dom, .. } => whole == Some(true) && !has_an_arrow(*dom),
            Expr::Do(block) => terms.extend(block.items.iter().flat_map(|it| match it {
            Expr::Lam { binders, body, .. } => {
            Expr::Let { ty, val, body, .. } => {
            Expr::Pi { .. } => whole == Some(true),
            Expr::Pi { binders, cod, .. } => {
            Expr::Seq(inside) => {
            Expr::Seq(items) => (items.iter()).any(|it| toks.text(src, cst.item_toks(it).0) == "←"),
            Expr::Seq(items) => {
            Expr::Unfold { body, .. } | Expr::Arrow { cod: body, .. } => terms.push(*body),
            goes = super::binders::needless(src, toks, cst, &words.tactics);
            if let Item::RecordUpdate { open, .. } = item {
            if let Some((open, close)) = goes.filter(may) {
            if let Some(opener) = opener.take() {
            if tok.kind == TokKind::LParen {
            imported: leaves.iter().map(|it| last(it.local())).collect(),
            Item::Name(_) => plain(first),
            Item::Name(_) => {
            Item::Numeral(_) => !before.is_some_and(|it| reserved(it.1)),
            Item::QName(_) => (ends || an_argument) && !atoms::has_a_hole(text),
            Item::Syntax { .. } => true,
            Item::Text(_) | Item::Underscore(_) | Item::I(_) | Item::F(_) => true,
            Item::Times(_) | Item::SigmaBinder { .. } | Item::Sys(_) => false,
            let &Item::Paren { open, inner, close } = item else {
            let (open, _) = around.pop().expect("the text has parsed");
            let an_option = |it: &[Item]| {
            let begins_one =
            let behind = trails || parted && a_comment(toks.trailing(TokIx(next as u32)));
            let earlier = &block.items[..block.items.len() - 1];
            let ends = k + 1 == items.len() && (k > 0 || whole.is_some());
            let Expr::Seq(inside) = cst.expr(inner) else {
            let goes = match inside[..] {
            let held = matches!(next, Some(Item::Proj(_) | Item::Levels { .. }))
            let last = before.map(|k| &mut fewer.toks[k]);
            let may = |(open, close): &(TokIx, TokIx)| {
            let next = items.get(k + 1);
            let next = k + 1 + (k + 1..).take_while(|&k| kind(k) == VClose).count();
            let outside = around.last().is_some_and(|it: &(usize, bool)| it.1);
            let parted = matches!(kind(next), Comma | Semi);
            let places = tactic.shapes().iter().flat_map(|shape| shape.places);
            let text = |it: &Item| toks.text(src, cst.item_toks(it).0);
            marked[block.kw.ix()] = block.items.len() > 1;
            needless[*open] = false;
            needless[k] = needless[open];
            needless[open] &= !(a_comment(toks.leading(t)) || trailed && behind);
            next => next.closes_bracket(),
            None => return done,
            reserved.extend(places.filter_map(|place| match place {
            reserved.extend(tactic.options().iter().map(|it| it.word));
            reserved: (!unseen).then_some(reserved),
            Semi | VSep if followed[close.ix()] => !a_block(),
            Some((tree, fewer)) => done = Some((fewer, tree)),
            tactics,
            tactics.insert(name);
            TokKind::Rw(Rw::Eq | Rw::MapsTo) => whole.is_some() && !a_block(),
            TokKind::Rw(Rw::In) => !a_block(),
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
            } else if let Some(last) = last.filter(|_| tok.trailing.0 < tok.trailing.1) {
            })),
            }));
            },
            };
            };
            };
            };
            };
        && let [one] = &items[..]
        && let Expr::Seq(items) = cst.expr(*inner)
        &self,
        &self,
        (elements > 1 || no_face && !beside(close.0 + 1, Rw::Arrow))
        (items, k, whole): (&[Item], usize, bool),
        (src, toks, cst): (&str, &Tokens, &Cst),
        (word, text): (&Item, &str),
        // (a list of one can be a face where a binder can stand)
        // (a round whose result does not parse is dropped)
        // (bare, it would make what stands before it a statement's binder)
        // (second in a statement it would be the statement's arrow)
        _ => &[],
        _ => None,
        _ => None,
        _ => None,
        before: Option<(&Item, &str)>,
        Decl::Def { lhs, .. } => Some(cst.expr_toks(*lhs).0),
        Decl::Ruleset { list, .. } => Some(*list),
        Decl::Use(line) => Some(line.applied.as_ref()?.whole),
        elements: usize,
        ends: bool,
        Expr::Seq(items) => &items[..],
        fewer.toks.push(tok);
        for (k, item) in items.iter().enumerate() {
        for (name, tactic) in crate::session::prim_tactics() {
        for item in items {
        if !goes.contains(&true) {
        if !tok.kind.is_virtual() {
        if goes {
        if kind(k).opens_bracket() {
        if let Expr::Do(block) = term {
        if let Expr::Do(block) = term {
        item = one;
        Item::RecordUpdate { of, .. } => Some(*of),
        last != name || self.imported.contains(name) || self.tactics.contains(name)
        let (open, close) = cst.item_toks(&items[k]);
        let (toks, cst) = done.as_ref().map_or((toks, cst), |it| (&it.0, &it.1));
        let a_block = || (0..close.ix()).rfind(|&k| !needless[k]).map(kind) == Some(VClose);
        let a_star = (toks.toks.windows(2))
        let a_tactic = |it| (self.tactics).contains(text(it).rsplit('.').next().expect("a name"));
        let an_argument = before.is_some_and(|(it, first)| match it {
        let an_arrow = toks.text(src, TokIx(open.0 + 2)) == "←";
        let beside = |t: u32, word| toks.kind(TokIx(t)) == TokKind::Rw(word);
        let ends = match kind(close.ix() + 1) {
        let Expr::Seq(items) = term else { continue };
        let fewer = goes.contains(&true).then(|| without(toks, &goes));
        let goes = ends && reaches_right && !an_arrow && !stay.contains(&close);
        let has_an_arrow = |e| match cst.expr(e) {
        let held = |it: &Item| matches!(it, Item::Proj(_) | Item::Levels { .. }) || text(it) == "←";
        let last = name.rsplit('.').next().expect("a name");
        let last = |t| toks.text(src, t).rsplit('.').next().expect("a name");
        let leaves = [cst.uses(), cst.uses_in_the_body()].concat();
        let mut goes = needless(src, toks, (cst, brought), &words);
        let mut reserved: TextSet<&str> = operators.flat_map(atoms::atoms).collect();
        let mut tactics = TextSet::default();
        let mut terms = Vec::new();
        let mut tok = tok;
        let names = (0..toks.len() as u32).map(|k| toks.text(src, TokIx(k)));
        let names = names.chain(crate::session::PRIM_SRC.split_whitespace());
        let no_face = match k {
        let operators = (names.flat_map(|it| it.split('.'))).filter(|it| atoms::has_a_hole(it));
        let plain = |name| !atoms::has_a_hole(name) && !reserved(name) && name != "←";
        let reaches_right = match cst.expr(inner) {
        let renamed = leaves.iter().filter(|it| tactics.contains(last(it.path)));
        let renamed = Vec::from_iter(renamed.map(|it| last(it.local())));
        let reserved = |it| (self.reserved.as_ref()).is_none_or(|set| set.contains(it));
        let Some(&Item::Paren { open, inner, close }) = items.last() else {
        let t = TokIx(k as u32);
        let text = |it: &Item| toks.text(src, cst.item_toks(it).0);
        let trails = a_comment(toks.trailing(t));
        let unseen = a_star || leaves.iter().any(|it| it.glob(src, toks));
        let whole = whole.filter(|_| items.len() == 1 && quiet(open, close));
        let whole = whole.get(&id).copied();
        match d {
        match fewer.and_then(|it| Some((crate::parse::parse(src, &it, stack).ok()?, it))) {
        match it {
        match term {
        match word {
        needless[close.ix()] |= goes;
        needless[open.ix()] |= goes;
        no_comment_between(toks, open.0, open.0 + 1)
        tactics.extend(renamed);
        trailed = trails || (needless[k] && trailed);
        whole.extend(all.map(|it| (it.ty, true)));
        whole.extend(terms.into_iter().map(|it| (it, true)));
        Words {
        |k: usize| marked[k] || (kind(k) == LBrace && kind(k - 1) == TokKind::Rw(Rw::Record));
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
        } else if kind(k).closes_bracket() {
        } else if let Some((open, braced)) = around.last_mut().filter(|it| marked[k] && it.1) {
        });
        };
        };
        };
        };
        };
    (cst, brought): (&Cst, &[Operator]),
    (cst, brought): (&Cst, &[Operator]),
    (heads.collect(), stay.map(|e| cst.expr_toks(e).1).collect())
    ) -> bool {
    ) -> bool {
    // (what goes can leave more to go)
    // the last token that is written, and the opener whose trivia and place the next one takes over
    // the last tokens of the statements that another follows
    // the open brackets, each with whether it, or what is around it once it goes, is a record's; and whether a comment trails the last token that stays
    // the words of the blocks of several statements, and the braces of updates
    /// It may be a part of an operator or a word of a tactic's call, which parentheses turn into a plain name. `None`: any name may, since a glob or an `open … use *` brings operators unseen.
    /// It may be a tactic, which at the head of an application would take what follows it.
    /// the prelude's tactics, also under the names that the file gives them
    /// Whether `word` means the same without parentheses. `ends`: nothing follows that a tactic could take. `before`: the item in front of it, with its first token.
    /// Whether a list of so many `elements` means the same without the parentheses that are the `k`th of `items`. `whole`: those stand where the grammar reads a whole term.
    Binder, ConDecl, Cst, Decl, Expr, ExprId, FieldDecl, Item, LamBinder, Stmt, TypedBinder,
    fewer
    fewer.toks.clear();
    fn may_be_a_tactic(&self, name: &str) -> bool {
    fn may_stand_bare(
    fn of_a_telescope(it: &Binder) -> Option<&TypedBinder> {
    for (&tok, &goes) in toks.toks.iter().zip(needless) {
    for (id, term) in (0..).map(ExprId).zip(cst.exprs()) {
    for d in &cst.decls {
    for k in (0..toks.len()).filter(|&k| !kind(k).is_virtual()) {
    for term in cst.exprs() {
    for term in cst.exprs() {
    item
    let (heads, stay) = kept_in_place(cst);
    let (mut around, mut trailed) = (Vec::new(), false);
    let (mut before, mut opener): (Option<usize>, Option<Token>) = (None, None);
    let a_comment = |all: &[Trivium]| all.iter().any(|it| matches!(it, Trivium::Comment(_)));
    let heads = cst.decls.iter().filter_map(|d| match d {
    let keeps_its_last = |d: &Decl| match d {
    let kind = |k: usize| toks.toks[k].kind;
    let mut done: Option<(Tokens, Cst)> = None;
    let mut fewer = toks.clone();
    let mut followed = vec![false; toks.len()];
    let mut marked = vec![false; toks.len()];
    let mut needless = vec![false; toks.len()];
    let mut whole = Map::default();
    let of_a_record =
    let quiet = |open: TokIx, close: TokIx| {
    let stay = cst.decls.iter().filter_map(keeps_its_last).chain(updated);
    let typed = |all: &mut dyn Iterator<Item = &TypedBinder>, whole: &mut Map<_, _>| {
    let updated = cst.exprs().iter().flat_map(|term| match term {
    let updated = updated.filter_map(|item| match item {
    let whole = whole_terms(cst);
    let words = Words::of(src, toks, cst);
    loop {
    needless
    pub imported: TextSet<&'s str>,
    pub reserved: Option<TextSet<&'s str>>,
    pub(super) fn bare_list(
    pub(super) fn of(src: &'s str, toks: &'s Tokens, cst: &Cst) -> Words<'s> {
    src: &str,
    src: &str,
    stack: antt_terms::StackBudget,
    tactics: TextSet<&'s str>,
    toks: &Tokens,
    toks: &Tokens,
    use TokKind::{Comma, Eof, LBrace, Semi, VClose, VSep};
    while let Item::Paren { inner, .. } = item
    whole
    words: &Words<'_>,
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
    }
    });
    });
    });
    };
    };
    };
) -> Option<(Tokens, Cst)> {
) -> Vec<bool> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The tokens that a text does not need (spec §7.5): parentheses round a λ, a `let`, an `unfold` or a `do` block that ends its term, round a whole term, a list or one word, and doubled ones; and
//! what [`super::binders`] finds.
/// `toks` without those tokens, and its tree. `None`: nothing was removed.
/// Of each token, whether it is a parenthesis that can go.
/// The one item inside all the parentheses of `item`, or `item`.
/// The terms that stand where the grammar reads a whole term, each with whether it may be an arrow there. (In a pattern `(x → h)` is no arrow.)
/// The tokens that begin a clause, and those that end what a `ruleset`, an applied `use` or an update reads: parentheses stay there.
/// What the text alone tells of a name that stands in parentheses.
/// What trails a closer that goes trails the token before it. So does what trails an opener on that token's line; else it leads the next token.
fn needless(
fn without(toks: &Tokens, needless: &[bool]) -> Tokens {
impl<'s> Words<'s> {
pub(crate) fn without_the_needless(
pub(super) fn inside<'c>(cst: &'c Cst, mut item: &'c Item) -> &'c Item {
pub(super) fn kept_in_place(cst: &Cst) -> (Set<TokIx>, Set<TokIx>) {
pub(super) fn whole_terms(cst: &Cst) -> Map<ExprId, bool> {
pub(super) struct Words<'s> {
use antt_text::atoms;
use crate::cst::{
use crate::hash::{Map, Set, TextSet};
use crate::session::operators::{Operator, may_begin_one};
use crate::token::{Rw, TokIx, TokKind, Token, Tokens, Trivium};
use super::binders::no_comment_between;
}
}
}
}
}
}
}
}
};
