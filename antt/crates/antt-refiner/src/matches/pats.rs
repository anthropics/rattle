// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Patterns as the compiler reads them (matches 4.1, 19.1).

use super::K;
use crate::{El, Res};
use antt_matches::text::{FieldLabel, Labels, Named, Pat, PatVar};
use antt_tree::finding::{Thing, TypeMismatch, Unsupported};
use antt_tree::rows::Kernel;
use antt_tree::syntax::{self, ArgLabel, ArgPat, List, Origin, PatHead, PatId, Var};
use antt_tree::{Item, Place, Tree};
use antt_values::{ConId, Name};
use std::rc::Rc;

type Patterns = (Vec<Pat<K>>, Vec<Named<K>>);
type Position<'p> =
    &'p mut dyn FnMut(&mut El, ArgLabel, usize, List<ArgPat>) -> Res<Vec<Option<usize>>>;

/// The patterns of a clause that a definition heads.
pub type Uses = Vec<(Item, Place)>;

pub fn pat_var(x: Var) -> PatVar {
    PatVar(x.ix() as u32)
}

/// None: no text has it, and `State::unwritten` names it.
pub fn var(tree: &Tree, x: PatVar) -> Option<Var> {
    Some(x.0 as usize)
        .filter(|&x| x < tree.vars())
        .map(Var::new)
}

pub fn label(el: &El, f: Name) -> FieldLabel<K> {
    let text = el.m.terms.bytes(f);
    let numeral = str::from_utf8(&text).ok().and_then(|it| it.parse().ok());
    let numeral = numeral.filter(|k: &usize| k.to_string().as_bytes() == text);
    numeral.map_or(FieldLabel::Word(f), FieldLabel::Place)
}

/// Whether the pattern binds the variable; the names of hypotheses are not looked at.
pub fn binds(p: &Pat<K>, x: Var) -> bool {
    let mut todo = vec![p];
    while let Some(p) = todo.pop() {
        match p {
            Pat::Variable { name, .. } if *name == pat_var(x) => return true,
            Pat::Con {
                explicit, named, ..
            } => todo.extend(explicit.iter().chain(named.iter().map(|it| &it.pat))),
            Pat::Tuple { parts, .. } => todo.extend(parts),
            Pat::WithHypothesis { field, .. } => todo.push(field),
            _ => {}
        }
    }
    false
}

impl El<'_, '_> {
    /// The admitted constructors for which a name stands.
    pub fn candidates(&mut self, items: &[Item]) -> (Vec<Item>, Vec<ConId>) {
        let each = |&item: &Item| match self.looks.row(item).kernel {
            Kernel::Con(c) => Some((item, self.m.con_id(c.data, c.con))),
            _ => None,
        };
        items.iter().filter_map(each).unzip()
    }

    pub fn pattern_name(&mut self, x: PatVar) -> Name {
        match var(self.tree, x) {
            Some(x) => self.name(self.tree[x].name),
            None => self.matches.unwritten[x.0 as usize - self.tree.vars()],
        }
    }

    pub fn unwritten(&mut self, name: Name) -> PatVar {
        self.matches.unwritten.push(name);
        PatVar((self.tree.vars() + self.matches.unwritten.len() - 1) as u32)
    }

    /// For each candidate, its implicit field of this name in these brackets.
    pub fn fields_named(&self, items: &[Item], by: ArgLabel) -> Vec<Option<usize>> {
        let name = self.tree.name(by.label.name);
        let fits = |it: &Option<antt_tree::rows::Implicit>| {
            (it.as_ref()).is_some_and(|it| it.name == name && it.instance == by.instance)
        };
        items
            .iter()
            .map(|&c| self.looks.row(c).telescope.iter().position(fits))
            .collect()
    }

    /// Of an implicit field: whether it is an instance.
    pub fn hidden_field(&self, c: ConId, k: usize) -> Option<bool> {
        let con = self.m.con_ref(c);
        let (data, con) = (self.m.outer_id(con.data.0).1, con.at);
        let row = (self.looks).row_of(Kernel::Con(antt_tree::ids::Con { data, con }))?;
        Some(self.looks.row(row).telescope.get(k)?.as_ref()?.instance)
    }

    pub fn pattern(&mut self, w: &mut Uses, p: PatId) -> Res<Pat<K>> {
        self.m.meter.probe();
        let (tree, at) = (self.tree, self.tree.pat_at(p));
        let name = |x: Var| Pat::Variable {
            name: pat_var(x),
            at: tree[x].at,
        };
        Ok(match tree[p] {
            syntax::Pat::Var(x) if tree[x].origin != Origin::Blank => name(x),
            syntax::Pat::Var(_) | syntax::Pat::Blank => Pat::blank(at),
