// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Contexts: the values' own, with what the text's names stand for and what holds for the text that is read.

use crate::El;
use antt_tree::finding::Mark;
use antt_tree::syntax::{DeclId, Marks, TmId, Var};
use antt_values as values;
use antt_values::{Name, Subst, Tm, Val};

/// A context. It is persistent: a problem that waits keeps its own. A variable's place is its level.
#[derive(Clone, Copy)]
pub struct Cx {
    pub k: values::Cx,
    names: u32,
    ambient: u32,
}

impl Cx {
    /// Two contexts with one key are one.
    pub fn key(self) -> ([u32; 2], Val) {
        ([self.names, self.ambient], self.k.env.list)
    }
}

/// What a written variable stands for.
#[derive(Clone, Copy)]
pub enum Named {
    /// the entry of this level
    Level(u32),
    /// A term and its type over the first `depth` entries, with no binder of its own: a pattern's variable that a match has solved.
    Term { tm: Tm, ty: Tm, depth: u32 },
    /// out of the text's reach: the subject's name in a case of an `elim` with no motive, by the case's number (matches/)
    Subject(u32),
    /// no name: what is told of the context here, by its number
    Told(u32),
}

impl Named {
    /// The level of the entry, if the name stands for one.
    pub fn entry(self, terms: &values::term::Terms) -> Option<u32> {
        match self {
            Named::Level(l) => Some(l),
            Named::Term { tm, depth, .. } => terms.var(tm).map(|x| depth - 1 - x),
            _ => None,
        }
    }

    /// The term and the type for which the name stands. Its row lies in the chain of `here`, so the first `depth` entries are those under
    /// which it was bound.
    pub fn written(self, m: &mut values::Machine, here: values::Cx) -> Option<[values::At; 2]> {
        let Named::Term { tm, ty, depth } = self else {
            return None;
        };
        let cx = m.outer(here, depth);
        Some([tm, ty].map(|tm| values::At { tm, cx }))
    }
}

/// For goals and refusals alone, with the values' context before it.
#[derive(Clone)]
pub enum Telling {
    Face(Subst),
    Mark(Mark<Tm>),
    /// a written name that hides others and has no entry
    NoEntry(Var),
    /// of the leaf of that number, whose terms are worked out when it is told
    OfALeaf(Mark<Tm>, u32),
}

/// What holds for a stretch of text. A rule that changes it gives the text beneath a context with the new one.
#[derive(Clone, Copy)]
pub struct Ambient {
    /// whose level parameters are in scope
    pub decl: DeclId,
    /// a signature, a shared parameter's type, a `data` or `record` declaration (s4 §4.4)
    pub declared_type: bool,
    /// the innermost candidate variable for look-ups (look.rs)
    pub instances: u32,
    /// how the members of the group and the `where` functions in scope are read (decl.rs, lift.rs)
    pub members: u32,
    /// the match whose recursive calls are served here (matches/)
    pub serving: u32,
    /// the leaf of a match whose body the text is; whether it is read the second time, for the check of clauses
    pub leaf: u32,
    pub second: bool,
    /// the clause in whose statement's context it is read then; 0: where the leaf read it
    pub there: u32,
    /// one more than the local form in whose case the text stands
    pub form: u32,
    /// how many cases hid their subject's name before the recursive call in whose arguments the text stands
    pub compared: u32,
    /// the faces that were assumed (face.rs)
    pub assumed: u32,
    /// the symbols that are assumed (seal.rs)
    pub unfolded: u32,
    /// in the text of an `unfold … in` that is lifted
    pub in_a_form: bool,
    /// one more than the number of the block whose parameters are read; else 0
    pub header: u32,
    /// the text is read once more, for a later name that shares it (seal.rs); 0: it is not
    pub again: u32,
    /// the terms of a `use` line: a look-up takes no private or generated instance
    pub listing: bool,
    /// the name that an `open` line opens, which each use reads again
    pub opens_a_name: bool,
    /// in the value of a `let` or of a `where` function; in a `where` block
    pub in_a_value: bool,
    pub in_where: bool,
    /// which reading of the innermost `where` function this is: copies of a clause and branches of a face read it again
    pub reading: u32,
    /// what tactics' calls go by (task/)
    pub calls: u32,
    pub copy: u32,
    /// which cases the catch-alls around cover here (seal.rs)
    pub case: u32,
    /// the one in which the innermost `where` function stands
    pub case_outside: u32,
    /// one more than the innermost copy of a local case around (levels.rs)
    pub copied: u32,
    /// a name of a clause that is copied stands for a value with parts
    pub split: bool,
    /// one more than the list of hypotheses that no text names here (hole.rs)
    pub unnamed: u32,
    /// in a term that was read for a host
    pub guest: bool,
    /// one more than the list of variables around the value whose fields are to be strict (seal.rs)
    pub parameters: u32,
}

#[derive(Clone, Copy)]
struct Row {
    outer: u32,
    /// its place in the chain, from 1
    place: u32,
    var: Option<Var>,
    named: Named,
    hint: Name,
    /// the row further out that names the same variable
    hides: u32,
    /// how many entries there are after it
    depth: u32,
    /// it makes the last of them
    binds: bool,
}

/// The chains of names. One chain is laid out, so that a walk down a text finds each name at once.
#[derive(Default)]
pub struct Names {
    rows: Vec<Row>,
    laid: Vec<u32>,
    of_var: Vec<u32>,
    ambients: Vec<Ambient>,
    tellings: Vec<(values::Cx, Telling)>,
}

impl Names {
    pub fn begin(&mut self, vars: usize, root: Ambient) {
        let none = Row {
            outer: 0,
            place: 0,
            var: None,
            named: Named::Level(0),
            hint: Name(0),
            hides: 0,
            depth: 0,
            binds: false,
        };
        self.rows.clear();
        self.rows.push(none);
        self.laid.clear();
        self.laid.push(0);
        self.of_var.clear();
        self.of_var.resize(vars, 0);
        self.tellings.clear();
        self.ambients.clear();
        self.ambients.push(root);
    }

    fn cut(&mut self, len: usize) {
        while self.laid.len() > len {
            let row = self.rows[self.laid.pop().expect("a row") as usize];
            if let Some(x) = row.var {
                self.of_var[x.ix()] = row.hides;
            }
        }
    }

    fn is_laid(&self, at: u32) -> bool {
        self.laid.get(self.rows[at as usize].place as usize) == Some(&at)
    }

    #[inline]
    fn lay(&mut self, at: u32) {
        if !self.is_laid(at) {
            self.lay_anew(at);
        }
    }

    fn lay_anew(&mut self, at: u32) {
        let up = |&r: &u32| Some(self.rows[r as usize].outer);
        let new =
            Vec::from_iter(std::iter::successors(Some(at), up).take_while(|&r| !self.is_laid(r)));
        self.cut(self.rows[at as usize].place as usize + 1 - new.len());
        for r in new.into_iter().rev() {
            self.laid.push(r);
            if let Some(x) = self.rows[r as usize].var {
                self.of_var[x.ix()] = r;
            }
        }
    }

    fn push(
        &mut self,
        outer: u32,
        var: Option<Var>,
        named: Named,
        hint: Name,
        (depth, binds): (u32, bool),
    ) -> u32 {
        self.lay(outer);
        let place = self.rows[outer as usize].place + 1;
        self.cut(place as usize);
        let at = self.rows.len() as u32;
        let hides = var.map_or(0, |x| std::mem::replace(&mut self.of_var[x.ix()], at));
        self.rows.push(Row {
            outer,
            place,
            var,
            named,
            hint,
            hides,
            depth,
            binds,
        });
        self.laid.push(at);
        at
    }

    fn tells(&mut self, cx: Cx, it: Telling) -> u32 {
        let named = Named::Told(self.tellings.len() as u32);
        self.tellings.push((cx.k, it));
        self.rows.push(Row {
            outer: cx.names,
            place: self.rows[cx.names as usize].place + 1,
            var: None,
            named,
            hint: Name(0),
            hides: 0,
            depth: cx.depth(),
            binds: false,
        });
        self.rows.len() as u32 - 1
    }

    pub fn telling(&self, number: u32) -> &(values::Cx, Telling) {
        &self.tellings[number as usize]
    }

    pub fn depth_at(&self, at: u32) -> u32 {
        self.rows[at as usize].depth
    }

    /// How many entries there are before it.
    pub fn depth_before(&self, at: u32) -> u32 {
        let it = self.rows[at as usize];
        it.depth - u32::from(it.binds)
    }

    /// The row of this number: the one before it, and what it says.
    pub fn row(&self, at: u32) -> (u32, Option<Var>, Named, Name) {
        let r = self.rows[at as usize];
        (r.outer, r.var, r.named, r.hint)
    }

    fn find(&mut self, at: u32, x: Var) -> Option<Named> {
        self.lay(at);
        let (mut r, place) = (self.of_var[x.ix()], self.rows[at as usize].place);
        while self.rows[r as usize].place > place {
