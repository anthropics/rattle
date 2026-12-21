// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A print as it is read back (`Copier::asking`).

use super::{
    Home, Item, Leaves, Level, NameWriter, Node, NodeId, Ref, Spelling, Syntax, Term, lay_out_once,
    layout_as,
};
use crate::copy::{Referent, Site};
use antt_terms::syntax::DefId;
use std::sync::Arc;

/// What a copier notes for [`Term::for_a_trial`].
#[derive(Default)]
pub(crate) struct ForATrial {
    /// each [`Node::Implicit`], behind the number of its first node, with its site and [`LeftOut::calls`]
    pub(crate) sites: Vec<(usize, NodeId, Site, Option<DefId>)>,
    /// the heads whose names stand for their items at the variables of the `module _` blocks around, which are not copied
    pub(crate) at_the_blocks: Vec<NodeId>,
    /// the heads whose names stand for their items at these first levels
    pub(crate) passed: Vec<(NodeId, Box<[Level]>)>,
}

/// A print as it is read back to see whether it says enough. Each name of an item or of a variable of the context is a word of its own, so that no scope is needed to read it, and
/// operators, opened names and what a short name stands for are written out. What the print leaves out is left out.
pub struct Trial {
    term: Term,
    /// what the word [`Trial::word`] of each number stands for
    pub words: Vec<Word>,
    /// each argument in braces that is left out, by the application to it or the constructor's node
    left_out: Vec<(NodeId, LeftOut)>,
    /// an argument in `⦃ ⦄` is left out
    pub looks_up: bool,
}

/// An argument in braces that a [`Trial`] leaves out.
#[derive(Clone)]
pub struct LeftOut {
    pub name: Arc<str>,
    pub site: Site,
    /// it names what no text at the place can
    pub is_hindered: bool,
    /// its head is an operator, which cannot stand between its operands if the argument is written
    pub of_an_operator: bool,
    /// of an instance: the definition at its head
    pub calls: Option<DefId>,
}

/// See [`Trial::words`].
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Word {
    /// a variable of the context, by its level
    Variable(u32),
    Item(Referent),
    /// a definition or a constructor at the variables of the blocks around
    AtTheBlocks(Referent),
    /// a constructor by a name that others have too
    Shared(Referent),
}

impl Trial {
    /// It begins each word, and stands in no other name of the text.
    const MARK: char = '§';

    pub fn word(k: usize) -> String {
        format!("{}{k}", Trial::MARK)
    }

    /// The text, and each argument that is left out with the byte at which its application begins. `None`: it is cut.
    pub fn text(
        &self,
        names: Option<NameWriter>,
        labels: Option<NameWriter>,
    ) -> Option<(String, Vec<(usize, &LeftOut)>)> {
        let (mut parts, leaves) = (Vec::new(), &mut Leaves::none());
        let noting = Some(&mut parts);
        let (syntax, term) = (Syntax::Surface, &self.term);
        let (text, cut) = lay_out_once(syntax, term, names, labels, None, noting, None, leaves);
        parts.sort_unstable_by_key(|it| it.0);
        let begins = |id: &NodeId| parts.binary_search_by_key(id, |it| it.0).ok();
        let left_out =
            (self.left_out.iter()).filter_map(|(id, it)| Some((parts[begins(id)?].1.start, it)));
        let left_out = left_out.collect();
        (!cut).then_some((text, left_out))
    }
}

impl Term {
    /// The levels of its variables that are the context's, once for each use.
    pub(crate) fn variables_of_the_context(&self) -> impl Iterator<Item = u32> {
        self.of_the_context.iter().map(|it| it.1)
    }

    pub(crate) fn writes_an_instance(&self) -> bool {
        (self.nodes.iter()).any(|it| matches!(it, Node::Implicit(x, _, false) if x.instance))
    }

    /// Whether the head of the application `id` is written by an operator's name.
    fn heads_an_operator(&self, mut id: NodeId) -> bool {
        while let (Node::App(f, _) | Node::Sibling(f, _), None) =
            (self.node(id), self.opened_as(Syntax::Surface, id))
        {
            id = *f;
        }
        let name = match (self.node(id), self.opened_as(Syntax::Surface, id)) {
            (_, Some(name)) => name,
            (Node::Def(Item::Known(r), _) | Node::Con(Item::Known(r), _), _) => &r.name,
            (Node::DataTy(r, _) | Node::RecordTy(r, _), _) => &r.name,
            _ => return false,
        };
        name.contains(crate::atoms::HOLE)
    }

    /// `None`: the text can't be read back. It holds a mark, a name with no referent, or a function being defined that takes implicit arguments (`in_hand`). `hidden`: no text at
    /// the place can use the variable.
    pub(crate) fn for_a_trial(
        &self,
        (referents, noted): &(Vec<(NodeId, Referent)>, ForATrial),
        [in_hand, hidden]: [&dyn Fn(u32) -> bool; 2],
    ) -> Option<Trial> {
        let shown = layout_as(Syntax::Surface, self, None, None);
        if shown.contains(['‹', '@', '…', Trial::MARK])
            || self.of_the_context.iter().any(|it| in_hand(it.1))
        {
            return None;
        }
        let mut term = Term {
            cap: None,
            plain: None,
            infix: Vec::new(),
            opened: Vec::new(),
            own_names: Vec::new(),
            values: Vec::new(),
            lent: Vec::new(),
            home: Home::default(),
            ..self.clone()
        };
        let mut heard = Vec::new();
        let mut levels_of = |term: &mut Term, head: NodeId, first: &[Level], own: NodeId| {
            let rest = match self.node(own) {
                Node::Def(_, ls) | Node::DataTy(_, ls) | Node::RecordTy(_, ls) => ls,
                _ => return,
            };
            let blank = self.is_quiet(Syntax::Surface, own);
            let rest = rest
                .iter()
                .map(|l| if blank { "_".into() } else { l.clone() });
            if let Node::Def(_, ls) | Node::DataTy(_, ls) | Node::RecordTy(_, ls) =
                &mut term.nodes[head.0 as usize]
            {
                *ls = first.iter().cloned().chain(rest).collect();
                heard.push(head);
