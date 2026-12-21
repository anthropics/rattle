// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A tactic's call as a closed task (s4 §4.13): terms go in, a term comes back. The core elaborates the text of a call; a tactic looks at
//! its forms at most.
//!
//! TERMS are the wire's nodes (docs/kernel/wire.md) with lists of names and levels of their own, and a [`Root`] is a node's number.
//! Every term of a task stands under ALL its `n` entries (so one value is written once), and under the binders that its field names.
//! Level parameters: the declaration's, then the open ones from outside the call, then an entry's own. A blank from outside is a node of
//! tag 51, which the wire to the kernel does not have, with its number in [`Task::open`]; it is applied to what stands for its variables.

use crate::bytes::{bytes_enum, bytes_struct};
use crate::finding::{Kind, Limit};
use crate::syntax::{CallId, DeclId, Item, Origin, Place, TmId, Tree, Var};
use std::collections::HashSet;

pub type Root = u32;

/// How a tactic's calls are read: the part of its row that the core goes by.
#[derive(Clone, Debug, PartialEq)]
pub struct Tactic {
    /// as its module exports it
    pub name: String,
    pub shapes: Vec<Shape>,
    pub form: Form,
    /// how the core elaborates the entries of a list
    pub reads: Reads,
    /// It uses the hypotheses in reach, so a call waits until their types are known.
    pub by_hypotheses: bool,
    /// It solves the blanks of an entry by matching. If not, the entry is taken as a function of its blanks, and refused if anything else
    /// in it is open.
    pub matches: bool,
    /// It refuses an open goal in its own words, also where other declarations read the term and the core would refuse for it.
    pub asks_for_its_goal: bool,
    /// A constructor's bare name in its list is a name; else it is read as a term.
    pub takes_constructors: bool,
    /// An argument for which it has not asked is not elaborated. Else its type is inferred, and it is put to the kernel.
    pub leaves_unread: bool,
    /// Its text determines its term, as a rule of typing does, so it need not wait for its context where other declarations read the term.
    pub chooses_nothing: bool,
    /// At its last word it may go by what is known, where its goal is no data.
    pub passes_over: bool,
    /// It may look at variables that are not in reach, so it is handed all.
    pub sees_all: bool,
}

impl Tactic {
    /// A listed term is one more hypothesis, of which it reads the type alone: the term may hold a hole.
    pub fn goes_by_types(&self) -> bool {
        self.reads == Reads::Applied && self.by_hypotheses && !self.matches
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct Shape {
    /// one for each argument of the call
    pub takes: Vec<Takes>,
    /// it begins with `only`: no variable around the call is in reach
    pub only: bool,
    /// it states its type; else it is checked against its goal
    pub states: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Takes {
    List,
    /// a term that states its type, read before the task is made
    Subject,
    /// a term that is read if the task asks for it ([`Term::rests`], [`Around::check`])
    Rest,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Form {
    Task,
    /// `cap`: a rule of the core's
    Cap,
    /// `first_of`: the core makes the calls of its list in turn, and reads the lists of those that it does not make
    FirstOf,
    /// for a plug-in's tactic of two terms: the core tries the first, and elaborates the second only if a call in the first finds nothing
    OrElse,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Reads {
    /// as any term that states its type: the omitted implicit arguments at its end become blanks
    Applied,
    /// those at its end stay: it is a function of them
    OfTheRest,
    /// Not before the task: each is handed as a name, and is read as a [`Takes::Rest`] is.
    OnDemand,
}

#[derive(Clone, Debug, PartialEq, Default)]
pub struct Task {
    pub nodes: Vec<u8>,
    /// how many level parameters the declaration has, and how many levels in sight are open
    pub levels: (u32, u32),
    /// the holes in sight, and the blanks for which the call does not wait, each after those that its type names
    pub open: Vec<Open>,
    /// what the declaration has defined and the kernel does not hold yet, each after those that it names
    pub locals: Vec<Local>,
    /// the symbols that hold here, in the order in which they were assumed
    pub symbols: Vec<u32>,
    /// the context, outermost first
    pub entries: Vec<Entry>,
    /// what else is assumed: one equation or one variable each, with the number of entries under which it holds
    pub faces: Vec<(u32, Root)>,
    /// the written variables in scope, by slot, each with its entry; `None`: it has none here
    pub written: Vec<(Var, Option<u32>)>,
    /// Entries that the text cannot name though it binds them: the subject of an `elim` in its cases.
    pub barred: Vec<u32>,
    /// entries that a recursion has bound out of their order, each with the entry by which it is sorted
    pub placed: Vec<(u32, u32)>,
    /// `None`: the shape states its type
    pub goal: Option<Root>,
    /// one for each argument, then the tactic's own set if the call has one
    pub args: Vec<Arg>,
    pub stands: Stands,
    /// what the declaration's limits leave: steps, bytes of values, the lowest address of the stack
    pub room: (u64, u64, usize),
}

impl Task {
    pub fn each_root(&mut self, f: &mut dyn FnMut(&mut Root)) {
        self.open.iter_mut().for_each(|it| f(&mut it.ty));
        for it in &mut self.locals {
            [&mut it.ty]
                .into_iter()
                .chain(&mut it.body)
                .for_each(&mut *f);
        }
        for it in &mut self.entries {
            it.ty.iter_mut().chain(&mut it.value).for_each(&mut *f);
        }
        self.faces.iter_mut().for_each(|it| f(&mut it.1));
        self.goal.iter_mut().for_each(&mut *f);
        let read = |it: &mut Read, f: &mut dyn FnMut(&mut Root)| {
            it.blanks.iter_mut().for_each(|blank| f(&mut blank.ty));
            [&mut it.term, &mut it.ty].into_iter().for_each(f);
        };
        for arg in &mut self.args {
            match arg {
                Arg::Rest => {}
                Arg::Subject(it) => read(it, f),
                Arg::List(all) => all.iter_mut().for_each(|it| match &mut it.is {
                    Is::Name(heads) => (heads.iter_mut())
                        .flat_map(|it| it.levels.iter_mut().chain(&mut it.args))
                        .for_each(&mut *f),
                    Is::Where(it, term) => [it].into_iter().chain(term).for_each(|it| read(it, f)),
                    Is::Term(it) => read(it, f),
                }),
            }
        }
    }

    /// The entries in reach, in their order (s4 §4.13).
    pub fn in_reach(&self, tree: &Tree) -> Vec<u32> {
        let mut written = self.written.clone();
        written.sort_by_key(|it| tree[it.0].slot);
        let last = written.iter().filter_map(|it| it.1).max();
        let count = self.entries.len().max(last.map_or(0, |l| l as usize + 1));
        let (mut taken, mut named) = (vec![false; count], vec![false; count]);
        (self.barred.iter()).for_each(|&l| taken[l as usize] = true);
        let (mut names, mut found) = (HashSet::new(), Vec::new());
        for &(var, entry) in written.iter().rev() {
            let seen = match tree[var].origin {
                Origin::Blank => false,
                Origin::Generated | Origin::Inserted => true,
                Origin::Written | Origin::Given => names.insert(tree[var].name),
            };
            let Some(entry) = entry else {
                continue;
            };
            named[entry as usize] = true;
            if seen && !std::mem::replace(&mut taken[entry as usize], true) {
                found.push(entry);
            }
        }
        // An instance variable that no text binds stands behind all that was bound before it. (The list is still the innermost first.)
        let unwritten = |l: &u32| self.entries[*l as usize].instance && !named[*l as usize];
        let mut instances = (0..self.entries.len() as u32)
            .rev()
            .filter(unwritten)
            .peekable();
        let mut all = Vec::with_capacity(found.len());
        for entry in found {
            all.extend(std::iter::from_fn(|| instances.next_if(|l| *l > entry)));
            all.push(entry);
        }
        all.extend(instances);
        all.reverse();
        all
    }
}

impl Term {
    pub fn each_root(&mut self, f: &mut dyn FnMut(&mut Root)) {
        [&mut self.term]
            .into_iter()
            .chain(&mut self.ty)
            .for_each(&mut *f);
        self.rests
            .iter_mut()
            .flat_map(|it| &mut it.1)
            .for_each(&mut *f);
        for (_, term, ty) in &mut self.dropped {
            [term, ty].into_iter().for_each(&mut *f);
        }
    }
}

/// A closed definition. A term names it as `Def id` at the declaration's own levels.
#[derive(Clone, Debug, PartialEq)]
pub struct Local {
    pub id: u32,
    /// its whole name
    pub name: String,
    /// the `where`-bound function that it is
    pub of: Option<DeclId>,
    pub ty: Root,
    /// `None`: a constant, as that of an `unfold … in` is from outside
    pub body: Option<Root>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Open {
    /// closed: a function type over the `arity` variables of its context
    pub ty: Root,
    pub arity: u32,
    pub at: Place,
    pub stands: For,
    /// its number in the core, for a refusal that names it
    pub number: u32,
}

/// Its terms name earlier entries alone.
#[derive(Clone, Debug, PartialEq)]
pub struct Entry {
    pub name: String,
    /// `𝕀`, `𝔽`, `[φ]` or a type; `None`: it is out of sight, and nothing in the task names it
    pub ty: Option<Root>,
    /// of a `let`, or of a variable that a match has defined; `None` also where the value is a hole
    pub value: Option<Root>,
    /// a candidate for look-ups
    pub instance: bool,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Arg {
    List(Vec<Listed>),
    Subject(Read),
    Rest,
}

/// An entry of a list; a set's members stand in its place.
#[derive(Clone, Debug, PartialEq)]
pub struct Listed {
    /// what stands after the mark `←`, and the entry with its mark
    pub text: TmId,
    pub whole: TmId,
    pub back: bool,
    /// the name of the set that brought it
    pub by: Option<TmId>,
    pub is: Is,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Is {
    /// The bare name of a definition, or of constructors, which is not elaborated. One head for each item that it names, with what that is
    /// applied to silently; empty if none is applied to anything.
    Name(Vec<Head>),
    /// the bare name of a `where`-bound function: the function here, with no argument of its own; and the entry read as a term, if it
    /// could be
    Where(Read, Option<Read>),
    Term(Read),
}

/// An item with what its name is given here: the levels (each as a `Type`) and parameters of the blocks that it shares, or what its `use`
/// line passes. Of a constructor: those of its data type.
#[derive(Clone, Debug, PartialEq)]
pub struct Head {
    pub item: Item,
    pub levels: Vec<Root>,
    pub args: Vec<Root>,
}

/// A term over what its reading has left open.
#[derive(Clone, Debug, PartialEq)]
pub struct Read {
    /// in the order of need; each type stands under those before it, `term` and `ty` under all
    pub blanks: Vec<Blank>,
    /// how many levels are left open
    pub levels: u32,
    pub term: Root,
    pub ty: Root,
    /// of each argument that it still takes, as far as its head tells: whether `⦃ ⦄` binds it
    pub in_brackets: Vec<bool>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Blank {
    pub ty: Root,
    pub at: Place,
    pub stands: For,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum For {
    /// `_`, or an omitted implicit argument
    Argument,
    /// the same under binders of the entry's text, as a function of their variables; or a part of what a comparison has found
    Inner,
    /// one under a λ that was read at a type with nothing open: no match seeks it
    Beneath,
    /// an omitted `⦃x⦄`
    Instance,
    /// a term whose check waits for other blanks of the entry ([`Around::settle`])
    Check,
    /// a recursive call that waits so
    Recursion,
    Hole,
    /// a term that is built, of which a comparison waits so
    Guard,
    /// a term that waits for a hole outside the entry too: it counts as a hole, and the blanks that its type names may stay open
    BesideAHole,
    /// of [`Task::open`]: an `Argument`, an `Instance` or a `Hole` that the call's own text has made
    OwnArgument,
    OwnInstance,
    OwnHole,
}

impl For {
    pub fn is_a_hole(self) -> bool {
        matches!(self, For::Hole | For::OwnHole | For::BesideAHole)
    }
}

/// Where the call stands, as far as a tactic may go by it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub struct Stands {
    /// in a signature, a `data` or `record` declaration, a block's parameters or an `open` line
    pub signature: bool,
    /// in the body of an `abbrev`; of an `unfoldable` definition
    pub abbrev: bool,
    pub unfoldable: bool,
    /// in the value of a `let`, or in the body of a `where`-bound function
    pub named: bool,
    /// a call of a row, or in a term that has another in reserve
    pub tried: bool,
    pub follows: Follows,
    /// in the text of a call that is tried
    pub in_a_try: bool,
    /// Nothing but the kernel reads its term, so the tactic need not check it.
    pub unread: bool,
    /// in a type, also inside a body
    pub in_a_type: bool,
    /// advice is sought
    pub seeks: bool,
    /// in a probe; `true`: in the run for its notes
    pub probe: Option<bool>,
}

/// What may follow if the call is refused: a set of these. If it is empty, the refusal stands.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub struct Follows(pub u8);

impl Follows {
    /// what its writer has in mind, who has asked for fewer steps than the default; or nothing, since its term goes nowhere
    pub const A_WORD: u8 = 1;
    /// a solution of what is open, for which the call may yet wait
    pub const A_SOLUTION: u8 = 2;
    /// another reading of the text around: the run of a recursion has turned to the blanks of its calls
    pub const A_READING: u8 = 4;
    /// the call once more, with the steps that it asks for
    pub const MORE_STEPS: u8 = 8;
    /// the task once more, with other values handed where they hold a hole
    pub const AN_ASK: u8 = 16;
    /// the run for the whole text, after the one up to an `open` line
    pub const THE_WHOLE: u8 = 32;
