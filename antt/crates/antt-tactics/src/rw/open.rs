







































                        held.extend(found);
                        let cx = tc.m.row(b).cx;
                        let found = found.map(|it| (var.key, it));
                        let found = typed.then(|| self.look_up(cx, ty)).flatten();
                        noted.terms.extend(found);
                        self.takes_from_outside(tc, b, &args, (cx, under));
                        todo.push((tc.m.quote(cx, v), cx, 0));
                    all.extend(levels_of(terms, node));
                    continue;
                    false
                    later.push(var);
                    None => self.takes(tc, b),
                    None => {
                    None if !is_own(tc, b) => {
                    Some(_) => return false,
                    Some(it) if typed && self.held(cx, it, ty) => held.push((var.key, it)),
                    Some(v) => {
                    todo.push((x, cx, under));
                    }
                    }
                    }
                && !noted.waiting.contains(&it.var.key)
                && !self.unify(Some(it.var.ty), it.val, note)
                && self.m.solution(it.blank).is_none()
                && written.iter().all(|it| it.blank != b)
                (cx, x) = self.m.assume(cx, dom);
                _ => break,
                _ => todo.extend(tc.m.terms.kids(head).map(|it| (it.0, cx, under + it.1))),
                antt_values::data::any_node(terms, ty, &mut met, |node| {
                ArgKind::Levels(_) => {}
                ArgKind::Named(_, t) | ArgKind::Explicit(t) => todo.push(t),
                ArgKind::Named(label, _) if tree.name(label.label.name) == name => return true,
                blank,
                continue;
                dom = self.m.pi_dom(pi);
                give(self, p, l);
                give(self, p, l);
                if !self.was_found_in_part(tc, head, k, x) {
                if self.is_open(cx, ty) {
                it.found.extend((!it.has(later.blank)).then_some(later));
                it.takes(self, b);
                it.takes(self, other.0);
                joined.extend(self.m.terms.level_pairs(l).map(|it| it.0));
                let (dom, x);
                let (ty, terms) = (self.m.quote(self.cx, it.var.ty), self.m.terms);
                let l = self.m.level_param(p);
                let pi = self.m.force(ty);
                let ty = self.noted_in(cx, var.ty, over, &held, &noted.levels);
                let typed = self.is_a_sort(cx, ty, over);
                match noted.of(var.key) {
                Node::Blank(b) => match tc.m.solution(b) {
                Node::Moved(inner, at) => todo.push((tc.m.instantiate(inner, at), cx, under)),
                return Err((it.blank, note));
                return later.iter().all(|it| noted.of(it.key).is_none());
                self.m.universe_at(l)
                Some(deeper @ Ok(_)) => root = deeper,
                stands,
                ty = self.m.pi_cod(pi, x);
                val,
                var,
                }
                }
                }
                });
                },
            && implicit_name(tc, head, k).is_some_and(|it| !gives_by_name(tc, self.entry.text, it))
            (val, ty) = (tc.m.app(val, x), tc.m.pi_cod(pi, x));
            ..Pattern::default()
            .chain(shown.iter().copied())
            .filter(|_| own && !self.has(blank))
            .filter(|b| shown.contains(b))
            .get(..it.arity as usize)
            _ => Some(1),
            _ => tc.m.terms.eliminated(t)?,
            _ => true,
            all.push(p);
            applied_to,
            blank,
            continue;
            entry,
            Err(p) => {
            for &(p, l) in noted.iter().filter(|it| open.contains(&it.0)) {
            for (k, &x) in args.iter().enumerate() {
            for _ in 0..self.open[b.0 as usize].arity {
            for later in after {
            for other in entry.blanks.iter().filter(|it| it.0 != after[0].blank) {
            for var in todo {
            For::Argument | For::OwnArgument => Some(0),
            For::Beneath => false,
            For::Inner => self.shown.contains(&blank),
            For::OwnArgument | For::OwnInstance | For::OwnHole
            found: Vec::new(),
            give(self, p, l);
            if later.is_empty() || held.len() == before {
            if let Some(note) = noted.of(it.var.key)
            if matches!(it.mark(self, b), Some(For::Argument | For::Inner))
            if self.has_a_bound(p) {
            if self.m.open_in(it.var.ty) != Is::Nothing {
            if self.m.terms.atom(l).is_none() {
            if tc.m.open_in_term(t) != Is::Terms || !self.met.insert((t, cx.depth + under)) {
            in_brackets: vars.iter().filter(marked).map(|it| it.var.key).collect(),
            it if it.is_a_hole() => None,
            it.met.clear();
            it.reads(self, ty);
            it.stands,
            let (before, mut later) = (held.len(), Vec::new());
            let (head, args) = tc.m.terms.applied(t);
            let (mut cx, mut ty) = (self.cx, self.m.row(b).ty);
            let (row, key) = (tc.m.row(blank), Key::Blank(blank));
            let (val, ty) = (row.own_value(), row.ty);
            let (x, pi) = (tc.m.eval_with(cx.env, &unseen, x), tc.m.force(ty));
            let after = it.found.split_off(first);
            let from = todo.len();
            let l = self.m.solved_level(l);
            let l = tc.m.solved_level(l);
            let open = open_levels(self, t);
            let ty = self.without_lets(self.cx, after[0].var.ty);
            let var = Var { key, own: 0, ty };
            levels: open_levels(self, term),
            match from_outside(self, cx, ty) {
            match it.kind {
            match tc.m.node(head) {
            met: Set::default(),
            Node::Blank(b) => return Some(b),
            Node::The(_, it) => it,
            None => tc.numbers.iter().all(|it| it.0 != b).then_some(For::Inner),
            None if !is_own(tc, b) => None,
            None if self.applied_to.contains(&b) => Some(For::Argument),
            noted.of(it.key).is_some() || looks_up && over.in_brackets.contains(&it.key)
            Ok(b) => self.m.row(b).own_value(),
            return Vec::new();
            return Vec::new();
            return;
            return;
            return;
            return;
            self.found.push(Open {
            shown: &shown,
            Some(it) => Some(it.1),
            stands: it.stands,
            tc.m.terms.has_blank(l)
            tc.m.tick();
            terms: vars.iter().map(|it| it.var).collect(),
            todo = later;
            todo[from..].reverse();
            val,
            var: Var { key, own, ty },
            {
            {
            |it: &Open| it.stands == For::Recursion || waits(it.stands) && head == Some(it.blank);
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
            }
            });
        );
        // (a blank's type names only earlier blanks, so this ends)
        // (a type is computed at notes that have been held, so one that names a later variable has a later turn)
        // (the term hides the arguments of a waiting recursive call or head; only its type may show them)
        [it.found, written].concat()
        _ = tc.unify(None, a, b);
        _ => (None, &[][..]),
        _ => None,
        all
        all.retain(|&b| met.insert(b));
        comes = open.next().is_some_and(|first| open.any(|it| it != first));
        else {
        Err(p) => (p < FIRST_BLANK + tc.outside.1).then_some(2),
        for &(p, l) in &noted.levels {
        for &(p, l) in noted.levels.iter().filter(|it| joined.contains(&it.0)) {
        for &x in args {
        for b in own
        for it in &tree[args] {
        for it in vars {
        for it in vars {
        for l in all {
        if !noted.levels.iter().any(|it| is_wanted(self, it.0)) {
        if args.iter().any(|&x| tc.m.terms.mentions(x, 0, bound)) {
        if is_wanted(tc, p) && !all.contains(&p) {
        if let Some(first) = it.found.iter().position(hides) {
        if noted.iter().any(|it| is_wanted(self, it.0)) {
        if self.m.open_blanks()[0] == 0 {
        if self.m.open_in(v) != Is::Terms {
        if sought && tc.m.solution(blank).is_none() && tc.is_of_the_call(blank) && !self.has(blank)
        is_in_part(tc, x)
        it.reads(self, term);
        let (it, (cx, under)) = (&tc.open[blank.0 as usize], at);
        let (key, own) = (Key::Blank(blank), it.arity);
        let (mut all, mut met) = (Vec::new(), Set::default());
        let (mut todo, mut held) = (Vec::from_iter(over.terms.iter().filter(wanted)), Vec::new());
        let (mut val, mut ty) = (tc.m.row(blank).own_value(), tc.m.row(blank).ty);
        let (t, mut all, mut met) = (self.without_lets(self.cx, v), Vec::new(), Set::default());
        let [a, b] = [own, l].map(|l| tc.m.universe_at(l));
        let applied_to = args.iter().filter_map(|&t| as_a_blank(self, t)).collect();
        let args = self.m.terms.applied(term).1;
        let bound = under + cx.depth.saturating_sub(tc.cx.depth);
        let head = blank_at_the_head(self, term);
        let hides =
        let marked = |it: &&Open| it.is_an_instance();
        let mut it = Left {
        let mut joined = Vec::new();
        let mut open = entry.levels.iter().map(|&l| {
        let mut root = from_outside(self, self.cx, v)?;
        let mut todo = vec![(term, tc.cx, 0)];
        let own = entry.blanks.iter().map(|it| it.0);
        let own = matches!(
        let own = tc.m.level_param(p);
        let shown = match root {
        let shown = Vec::from_iter(sought.iter().flat_map(|&v| self.open_blanks(v)));
        let Some(args) = args
        let Some(stands) = self.mark(tc, blank) else {
        let sought = match stands {
        let syntax::Tm::App(_, args) = tree[t] else {
        let unseen = vec![Val::DEAD; under as usize];
        let wanted = |it: &&Var| {
        let written = std::mem::take(&mut it.found);
        loop {
        match self.entry.blanks.iter().find(|it| it.0 == b) {
        matches!(self.stands, For::Instance | For::OwnInstance)
        Node::Blank(b) => Some(b),
        Node::Def(_, ls)
        Node::Type(l) => (Some(l), &[][..]),
        Ok(())
        Ok(())
        Ok(b) => match tc.open.get(b.0 as usize)?.stands {
        Pattern {
        return None;
        return Vec::new();
        self.found.iter().any(|it| it.blank == b)
        self.found.push(Open {
        self.m.open_blanks_of(t, &mut all);
        Some((root, shown))
        t = match tc.m.node(t) {
        tc.settle(entry, last)
        while let Ok(b) = root {
        while let Some((t, cx, under)) = todo.pop() {
        {
        {
        | Node::Data(_, _, ls)
        | Node::Elim(_, _, ls, ..) => (None, terms.levels(ls)),
        | Node::PathCon(_, ls)
        | Node::Record(_, ls)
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
        }
        }
        }
        }
        }
        });
        });
        },
        };
        };
        };
        };
        };
        };
        };
        };
    (tc.m).every_open_in_term(t, &mut Set::default(), &mut all);
    (tc.m).every_open_in_term(t, &mut Set::default(), &mut open);
    /// A blank from outside at `args`, terms of `cx` under so many binders.
    /// Argument `k` of a definition is implicit, the text leaves it out, and a comparison has found a term with blanks for it.
    /// how the text came by it
    /// note get what a look-up finds. It solves nothing.
    /// outside or of another text has none.
    /// Parts that a comparison has split off, and what lies under a binder, count only if one of `sought` shows them.
    /// preferred to other unknowns; if its type hangs on another one from outside, that is given, down to the root.
    /// refused, and gives that; nothing is undone.
    /// Solves the levels that have a bound, and then `vars` in turn, passing over notes that wait. It stops at the first note that is
    /// Solves the noted levels that are unsolved in `t`.
    /// Solves the noted levels that the types of `vars` write inside a join, where unification could not.
    /// The blank's mark in this entry. One that the text did not make is an `Argument` if the term is applied to it, else `Inner`; one from
    /// the blanks in the values that will be matched
    /// The open blanks of a term of the call's context, from left to right.
    /// The pattern over these unknowns and the unsolved levels of `term`.
    /// the same for the matcher
    /// The unknown from outside, holes apart, whose solution may change the value; and a value that shows it. An argument is
    /// The unknowns of `entry`, in the order in which `term` writes them; `term` may apply the entry to blanks that the tactic has made.
    /// The unsolved blanks that the value shows when solutions and `let`s are written out, from left to right and without repeats.
    /// those to which the term is applied
    /// what a note is unified with; a blank that came from outside is applied to the variables over which it was made
    /// Whether each note is of its variable's type, which has to be closed by the notes. With `looks_up`, instance arguments that lack a
    all
    applied_to: Vec<BlankId>,
    b.0 as usize >= tc.open.len()
    entry: &'x Opened,
    false
    fn commit(&mut self, vars: &[Open], noted: &Binds) -> Result<(), (BlankId, Val)> {
    fn commit(&mut self, vars: &[Open], noted: &Binds) -> Result<(), (BlankId, Val)>;
    fn commit_joined(&mut self, vars: &[Open], noted: &Binds) {
    fn commit_joined(&mut self, vars: &[Open], noted: &Binds);
    fn commit_levels(&mut self, t: Tm, noted: &[(u32, Level)]) {
    fn commit_levels(&mut self, t: Tm, noted: &[(u32, Level)]);
    fn hangs_on(&mut self, v: Val) -> Option<(Result<BlankId, u32>, Val)> {
    fn hangs_on(&mut self, v: Val) -> Option<(Result<BlankId, u32>, Val)>;
    fn has(&self, b: BlankId) -> bool {
    fn left_open(&mut self, term: Tm, entry: &Opened, sought: &[Val]) -> Vec<Open> {
    fn left_open(&mut self, term: Tm, entry: &Opened, sought: &[Val]) -> Vec<Open>;
    fn mark(&self, tc: &Tc, b: BlankId) -> Option<For> {
    fn noted_well(&mut self, cx: Cx, over: &Pattern, noted: &mut Binds, looks_up: bool) -> bool {
    fn noted_well(&mut self, cx: Cx, over: &Pattern, noted: &mut Binds, looks_up: bool) -> bool;
    fn open_blanks(&mut self, v: Val) -> Vec<BlankId> {
    fn open_blanks(&mut self, v: Val) -> Vec<BlankId>;
    fn pattern_of(&mut self, vars: &[Open], term: Tm) -> Pattern {
    fn pattern_of(&mut self, vars: &[Open], term: Tm) -> Pattern;
    fn reads(&mut self, tc: &mut Tc, term: Tm) {
    fn takes(&mut self, tc: &Tc, blank: BlankId) {
    fn takes_from_outside(&mut self, tc: &mut Tc, blank: BlankId, args: &[Tm], at: (Cx, u32)) {
    fn was_found_in_part(&self, tc: &mut Tc, head: Tm, k: usize, x: Tm) -> bool {
    for p in open.into_iter().filter_map(Result::err) {
    found: Vec<Open>,
    if !comes {
    if comes {
    if is_wanted(tc, p) {
    if tc.m.open_blanks()[1] == 0 {
    if tc.open.is_empty() && tc.outside.1 == 0 || tc.m.open_in(v) == Is::Nothing {
    let (mut open, mut all) = (Vec::new(), Vec::new());
    let (one, all) = match node {
    let (t, mut all) = (tc.m.quote(cx, v), Vec::new());
    let (tree, mut todo) = (tc.tree, vec![text]);
    let mut comes = entry.blanks.iter().any(waits);
    let open = |it: &&(BlankId, For)| it.1 == so && tc.m.solution(it.0).is_none();
    let rank = |it: &Result<BlankId, u32>| match *it {
    let ranked = all.into_iter().filter_map(|it| Some((rank(&it)?, it)));
    let waits = |it: &(BlankId, For)| waits(it.1) && tc.m.solution(it.0).is_none();
    loop {
    match tc.m.node(t) {
    matches!(it, For::Check | For::Recursion | For::Guard)
    met: Set<(Tm, u32)>,
    one.into_iter().chain(all.iter().copied())
    p >= FIRST_BLANK + tc.outside.1 && tc.m.level_is_open(p)
    pub blank: BlankId,
    pub fn is_an_instance(&self) -> bool {
    pub stands: For,
    pub val: Val,
    pub var: Var,
    ranked.min_by_key(|it| it.0).map(|it| it.1)
    shown: &'x [BlankId],
    tc.m.terms.hole(t) && as_a_blank(tc, tc.m.terms.head_of(t)).is_none()
    Vec::from_iter(entry.blanks.iter().filter(open).map(|it| it.0))
    while let Some(t) = todo.pop() {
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
    }
    }
    }
    }
    }
    }
    }
    }
    } else {
    };
    };
#[derive(Clone, Copy)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The unknowns of an entry as variables of a match: which they are, how notes are tested, and how they are solved. `cc` shares all this.
/// An open level that the task may solve.
/// An unknown of an entry.
/// and some are not.
/// Calls [`Tc::settle`], which is costly, only if it can tell something: a text of the entry is unfinished, or some of its levels are known
/// It holds blanks, and no blank heads it.
/// It stands for a text that the core has yet to finish.
/// The blank on which the term's eliminations stand, if it is one.
/// The blank was made by the task, and did not come from outside the call.
/// The entry's blanks that have this mark and are unsolved.
/// The level gets its note. If that fails it stays open, and is refused as such.
/// The levels of the task's own that are open in the term, each once.
/// What `left_open` has gathered.
/// What is open in the value as `quote` writes it, which hides what a `let` that it names binds, and comes from outside the call: an argument, else another blank, else a level.
/// Whether the text gives some argument by this name, whatever the head: at its own application, or at one that is nested in arguments.
fn from_outside(tc: &mut Tc, cx: Cx, v: Val) -> Option<Result<BlankId, u32>> {
fn give(tc: &mut Tc, p: u32, l: Level) {
fn gives_by_name(tc: &Tc, text: TmId, name: &str) -> bool {
fn is_wanted(tc: &Tc, p: u32) -> bool {
fn levels_of<'h>(terms: &'h Terms, node: Node) -> impl Iterator<Item = Level> + 'h {
fn open_levels(tc: &mut Tc, t: Tm) -> Vec<u32> {
fn waits(it: For) -> bool {
impl Left<'_> {
impl Open {
impl Opens for Tc<'_, '_> {
pub fn as_a_blank(tc: &Tc, t: Tm) -> Option<BlankId> {
pub fn blank_at_the_head(tc: &Tc, mut t: Tm) -> Option<BlankId> {
pub fn is_in_part(tc: &Tc, t: Tm) -> bool {
pub fn is_own(tc: &Tc, b: BlankId) -> bool {
pub fn marked(tc: &Tc, entry: &Opened, so: For) -> Vec<BlankId> {
pub fn settle(tc: &mut Tc, entry: &Opened, last: bool) -> Res {
pub struct Open {
pub trait Opens {
struct Left<'x> {
use antt_tree::call::For;
use antt_tree::syntax::{self, ArgKind, TmId};
use antt_values::term::Terms;
use antt_values::{BlankId, Cx, FIRST_BLANK, Level, Node, Open as Is, Set, Tm, Val};
use crate::list::Opened;
use crate::matcher::{Binds, Key, Var};
use crate::motive::Pattern;
use crate::{Res, Tc};
use super::head::implicit_name;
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
}
}
}
