














                        .collect(),
                        at: self.tree[var].at,
                        given.push(self.pattern(w, p)?);
                        let (binder, binds) = (Thing::Label(by.label.name, instance), true);
                        name: pat_var(var),
                        return Err(TypeMismatch::InOtherBrackets { binder, binds }.at(by.label.at));
                    (label(self, name), f.at)
                    after,
                    after,
                    at,
                    at,
                    at: tree[h].at,
                    con, field, var, ..
                    cons,
                    explicit: explicit.into(),
                    field,
                    hypothesis,
                    if found.iter().all(Option::is_none) && others.iter().any(Option::is_some) {
                    if let ArgPat::Explicit(p) = arg {
                    labels: Labels::places(),
                    let (found, instance) = (el.fields_named(items, by), !by.instance);
                    let name = self.name(f.name);
                    let others = el.fields_named(items, ArgLabel { instance, ..by });
                    name(x)
                    name_at: by.label.at,
                    name_at: self.tree[var].at,
                    named: named.into(),
                    Ok(found)
                    parts,
                    passed_over: false,
                    passed_over: true,
                    pat: Pat::Variable {
                    pat: self.pattern(w, p)?,
                    Pat::blank(tree[x].at)
                    positions: (items.iter().map(|&c| (c == con).then_some(field as usize)))
                    positions: position(self, by, after, args.skip(k))?,
                    }
                    }
                    },
                ArgPat::Explicit(p) => explicit.push(self.pattern(w, p)?),
                ArgPat::Named(by, p) => named.push(Named {
                ArgPat::PassedOver {
                explicit, named, ..
                for &arg in &tree[args] {
                let (explicit, named) = self.patterns(w, args, &mut named, items)?;
                let (items, cons) = self.candidates(&tree[items]);
                let (spelled, mut given) = (self.spelled_for(p, item, args)?, Vec::new());
                let blank = hypothesis.is_none() && tree[x].origin == Origin::Blank;
                let field = Rc::new(if blank {
                let hypothesis = (tree[h].origin != Origin::Blank).then(|| pat_var(h));
                let items = &items[..];
                let labels = labels.collect::<Labels<K>>().with_a_rest(rest);
                let labels = tree[parts].iter().map(|(f, _)| {
                let mut named = |el: &mut El, by: ArgLabel, _, _| {
                let parts = parts.collect::<Res<_>>()?;
                let parts = parts.collect::<Res<_>>()?;
                let parts = tree[parts].iter().map(|&(_, p)| self.pattern(w, p));
                let parts = tree[parts].iter().map(|&p| self.pattern(w, p));
                Pat::Con {
                Pat::Tuple {
                Pat::Tuple { parts, labels, at }
                Pat::WithHypothesis {
                return Err(Unsupported::PatternOnAConstructorBeingDeclared.at(at));
                spelled.shape.pattern(self, &given, at)
                w.push((item, at));
                }
                }
                }
                }
                } => passed.push(Named {
                } else {
                }),
                }),
                });
                });
                };
            (it.as_ref()).is_some_and(|it| it.name == name && it.instance == by.instance)
            .collect()
            .iter()
            .map(|&c| self.looks.row(c).telescope.iter().position(fits))
            _ => None,
            _ => {}
            at: tree[x].at,
            Kernel::Con(c) => Some((item, self.m.con_id(c.data, c.con))),
            let after = explicit.len();
            match arg {
            name: pat_var(x),
            None => self.matches.unwritten[x.0 as usize - self.tree.vars()],
            Pat::Con {
            Pat::Tuple { parts, .. } => todo.extend(parts),
            Pat::Variable { name, .. } if *name == pat_var(x) => return true,
            Pat::WithHypothesis { field, .. } => todo.push(field),
            Some(x) => self.name(self.tree[x].name),
            syntax::Pat::Con(PatHead::Con(items), args) => {
            syntax::Pat::Con(PatHead::Def(item), args) => {
            syntax::Pat::Con(PatHead::Own(..), _) => {
            syntax::Pat::Hyp(x, h) => {
            syntax::Pat::Record { parts, rest } => {
            syntax::Pat::Tuple(parts) => {
            syntax::Pat::Var(_) | syntax::Pat::Blank => Pat::blank(at),
            syntax::Pat::Var(x) if tree[x].origin != Origin::Blank => name(x),
            }
            }
            }
            }
            }
            }
            }
            } => todo.extend(explicit.iter().chain(named.iter().map(|it| &it.pat))),
        &mut self,
        .filter(|&x| x < tree.vars())
        .map(Var::new)
        args: List<ArgPat>,
        for (k, &arg) in self.tree[args].iter().enumerate() {
        items
        items.iter().filter_map(each).unzip()
        items: &[Item],
        let (data, con) = (self.m.outer_id(con.data.0).1, con.at);
        let (mut explicit, mut named, mut passed) = (Vec::new(), Vec::new(), Vec::new());
        let (tree, at) = (self.tree, self.tree.pat_at(p));
        let con = self.m.con_ref(c);
        let each = |&item: &Item| match self.looks.row(item).kernel {
        let fits = |it: &Option<antt_tree::rows::Implicit>| {
        let name = self.tree.name(by.label.name);
        let name = |x: Var| Pat::Variable {
        let row = (self.looks).row_of(Kernel::Con(antt_tree::ids::Con { data, con }))?;
        match p {
        match var(self.tree, x) {
        named.append(&mut passed);
        Ok((explicit, named))
        Ok(match tree[p] {
        PatVar((self.tree.vars() + self.matches.unwritten.len() - 1) as u32)
        position: Position,
        self.m.meter.probe();
        self.matches.unwritten.push(name);
        Some(self.looks.row(row).telescope.get(k)?.as_ref()?.instance)
        w: &mut Uses,
        }
        }
        }
        })
        };
        };
        };
    &'p mut dyn FnMut(&mut El, ArgLabel, usize, List<ArgPat>) -> Res<Vec<Option<usize>>>;
    ) -> Res<Patterns> {
    /// For each candidate, its implicit field of this name in these brackets.
    /// Of an implicit field: whether it is an instance.
    /// The admitted constructors for which a name stands.
    /// The explicit patterns and the named ones, of a constructor with these candidates or of a clause. `position`: of a name that is
    /// written after so many explicit patterns, as the first of those that are left.
    false
    let mut todo = vec![p];
    let numeral = numeral.filter(|k: &usize| k.to_string().as_bytes() == text);
    let numeral = str::from_utf8(&text).ok().and_then(|it| it.parse().ok());
    let text = el.m.terms.bytes(f);
    numeral.map_or(FieldLabel::Word(f), FieldLabel::Place)
    PatVar(x.ix() as u32)
    pub fn candidates(&mut self, items: &[Item]) -> (Vec<Item>, Vec<ConId>) {
    pub fn fields_named(&self, items: &[Item], by: ArgLabel) -> Vec<Option<usize>> {
    pub fn hidden_field(&self, c: ConId, k: usize) -> Option<bool> {
    pub fn pattern(&mut self, w: &mut Uses, p: PatId) -> Res<Pat<K>> {
    pub fn pattern_name(&mut self, x: PatVar) -> Name {
    pub fn patterns(
    pub fn unwritten(&mut self, name: Name) -> PatVar {
    Some(x.0 as usize)
    while let Some(p) = todo.pop() {
    }
    }
    }
    }
    }
    }
    }
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Patterns as the compiler reads them (matches 4.1, 19.1).
/// None: no text has it, and `State::unwritten` names it.
/// The patterns of a clause that a definition heads.
/// Whether the pattern binds the variable; the names of hypotheses are not looked at.
impl El<'_, '_> {
pub fn binds(p: &Pat<K>, x: Var) -> bool {
pub fn label(el: &El, f: Name) -> FieldLabel<K> {
pub fn pat_var(x: Var) -> PatVar {
pub fn var(tree: &Tree, x: PatVar) -> Option<Var> {
pub type Uses = Vec<(Item, Place)>;
type Patterns = (Vec<Pat<K>>, Vec<Named<K>>);
type Position<'p> =
use antt_matches::text::{FieldLabel, Labels, Named, Pat, PatVar};
use antt_tree::finding::{Thing, TypeMismatch, Unsupported};
use antt_tree::rows::Kernel;
use antt_tree::syntax::{self, ArgLabel, ArgPat, List, Origin, PatHead, PatId, Var};
use antt_tree::{Item, Place, Tree};
use antt_values::{ConId, Name};
use crate::{El, Res};
use std::rc::Rc;
use super::K;
}
}
}
}
}
