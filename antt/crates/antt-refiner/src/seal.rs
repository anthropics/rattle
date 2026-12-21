// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Seals, `unfolding` lines, twins and `unfold … in` (s4 §4.12, §4.14, §4.15).

use crate::block::Shared;
use crate::decl::{Stated, binder_sort};
use crate::items::{Body, Question};
use crate::lift::{Closing, Unclosed};
use crate::wait::{Ending, Ends, Late, Mark, On, Role as Blanks, Site, Speaks, Until, When};
use crate::{Cx, El, Goal, Named, Out, Res, Sort};
use antt_tree::finding::parts::ReadAgain;
use antt_tree::finding::{
    BlankOrigin, CannotInfer, DependsOnUnadmitted, ExpectedType, Matter, NotYetSupported, Scope,
    Thing,
};
use antt_tree::ids::{Ref, Table};
use antt_tree::made::{About, NoteKind, Role};
use antt_tree::names::{Made, segments};
use antt_tree::rows::{Kernel, Kind};
use antt_tree::syntax::{self, ArgPat, DeclId, DeclKind, List, Tm as Text, TmId};
use antt_tree::{Finding, Item, Place};
use antt_values::conv::Reads;
use antt_values::globals::Field;
use antt_values::hash::{Map, Set};
use antt_values::{Binder, BlankId, DefId, Entry, Held, Name, Node, SymId, Tm, Val, View};
use std::rc::Rc;

/// A twin's body has no more nodes, as a tree.
const SHORTHAND: usize = 256;

#[derive(Default)]
pub struct Forms {
    /// the symbols that are assumed, in the order of assumption: lists that contexts name
    unfolded: Vec<Vec<SymId>>,
    /// by number: the form, and whether it has been read
    numbers: Vec<(TmId, bool)>,
    /// the numbers that were given, in order
    taken: Vec<usize>,
    /// the forms that open nothing
    idle: Vec<TmId>,
    /// what a copy of a clause covers, within the copy around it
    cases: Map<(u32, Vec<u32>), u32>,
    /// all that were put, withdrawn or not, each with its text
    constants: Vec<(Tm, TmId)>,
    /// the calls in forms and in `where` functions beside them, with their terms and types
    calls: Vec<(TmId, Cx, Tm, Val)>,
    /// what look-ups have found there
    found: Vec<(Cx, Tm)>,
    /// two readings of a type, in which something is open
    twice: Vec<(Cx, TmId, [Val; 2])>,
    /// each reading of a form, with its context and what it became
    read: Vec<(TmId, Cx, Tm)>,
    /// texts that are read once more, each with how many variables have come in since
    again: Vec<(First, u32)>,
    /// [`El::value_with_strict_fields`], once it has been asked
    strict: Option<Option<TmId>>,
    /// the levels of the variables around it: lists that contexts name
    parameters: Vec<Vec<u32>>,
}

/// What becomes of a term that still waits when the type around it has been read.
#[derive(Clone, Copy)]
pub enum AtTheEnd {
    /// also at a binder inside a `let`, form or check
    Refused(ReadAgain, bool),
    Speaks,
}

/// The first reading of a text that several names share.
#[derive(Clone, Copy)]
pub struct First {
    pub cx: Cx,
    text: TmId,
    /// it serves the later names
    pub serves: bool,
    /// what it has left open, as a refusal names it
    open: Option<On>,
    unsaid: Option<(usize, On)>,
    since: Mark,
}

#[derive(Clone, Copy)]
pub struct FormsMark([usize; 7]);

impl Forms {
    pub fn how_many(&self) -> usize {
        self.constants.len()
    }

    pub fn mark(&self) -> FormsMark {
        FormsMark([
            self.numbers.len(),
            self.taken.len(),
            self.read.len(),
            self.idle.len(),
            self.calls.len(),
            self.found.len(),
            self.twice.len(),
        ])
    }

    pub fn back_to(&mut self, mark: FormsMark) {
        let FormsMark([numbers, taken, read, idle, calls, found, twice]) = mark;
        self.twice.truncate(twice);
        self.calls.truncate(calls);
        self.found.truncate(found);
        (self.taken.drain(taken..)).for_each(|k| self.numbers[k].1 = false);
        self.idle.truncate(idle);
        self.numbers.truncate(numbers);
        self.read.truncate(read);
    }
}

fn variables_of(tree: &syntax::Tree, cof: syntax::CofId, all: &mut Vec<syntax::Var>) {
    let mut work = vec![cof];
    while let Some(it) = work.pop() {
        match tree[it] {
            syntax::Cof::Eq(r, s) => all.extend([r, s].into_iter().filter_map(|it| match it {
                syntax::Dim::Var(x) => Some(x),
                _ => None,
            })),
            syntax::Cof::And(a, b) | syntax::Cof::Or(a, b) => work.extend([a, b]),
            syntax::Cof::Forall(_, it) => work.push(it),
            syntax::Cof::Var(x) => all.push(x),
        }
    }
}

/// A form that has been read and is to be lifted.
struct Form {
    psi: Vec<SymId>,
    /// the constant's type and what it stands for, in the form's context
    ty: Tm,
    tm: Tm,
    /// the type is a subtype of the form's
    bounded: bool,
    text: TmId,
    /// the levels of variables that the constant takes though it does not need them
    parameters: Vec<u32>,
}

fn takes_nothing_apart(tree: &syntax::Tree, p: syntax::PatId) -> bool {
    matches!(tree[p], syntax::Pat::Var(_) | syntax::Pat::Blank)
}

/// The body of a λ or a `let` that binds names alone.
fn beneath_plain_binders(tree: &syntax::Tree, t: TmId) -> Option<TmId> {
    let plain = |it: &syntax::LamBinder| !matches!(it, syntax::LamBinder::Pattern(..));
    match tree[t] {
        Text::Lam(all, body) => tree[all].iter().all(plain).then_some(body),
        Text::Let { pat, body, .. } => takes_nothing_apart(tree, pat).then_some(body),
        _ => None,
    }
}

/// What a term needs of a place where other modules see it, and what they would meet without it.
#[derive(Clone, Copy)]
struct Need {
    /// that this is assumed; none: no place will do
    symbol: Option<SymId>,
    hidden: Item,
    /// the definition in whose body it stands
    through: Option<Item>,
    by_a_form: bool,
    in_a_block: bool,
}

struct Known {
    /// what the declaration's own line assumes
    open: Held,
    /// what each definition needs beyond that
    needs: Map<DefId, Vec<Need>>,
    /// How many forms the walk is in. Outside them nothing can meet a need, so the walk stops at the first.
    forms: u32,
    /// whether private types count too
    types: bool,
}

impl Need {
    fn never(hidden: Item) -> Need {
        Need {
            symbol: None,
            hidden,
            through: None,
            by_a_form: false,
            in_a_block: false,
        }
    }
}

/// The item that the node names.
pub fn item_named(m: &mut antt_values::Machine, t: Tm) -> Option<Kernel> {
    use antt_tree::ids::{Con, Sort};
    Some(match m.node(t) {
        Node::Def(d, _) => Kernel::Def(m.outer_id(d.0).1),
        Node::Data(d, sort, _) => Kernel::Sort(Sort {
            data: m.outer_id(d.0).1,
            sort,
        }),
        Node::Record(r, _) => Kernel::Record(m.outer_id(r.0).1),
        Node::Con(c, _) | Node::PathCon(c, _) => {
            let c = m.con_ref(c);
            let (data, con) = (m.outer_id(c.data.0).1, c.at);
            Kernel::Con(Con { data, con })
        }
        _ => return None,
    })
}

impl El<'_, '_> {
    /// The symbols under which the named definitions unfold (s4 §4.14).
    #[expect(
        clippy::disallowed_methods,
        reason = "face_of has read the seal, and greatest_of reads the bounds"
    )]
    pub fn guard(&mut self, names: List<syntax::Named>) -> Res<Vec<SymId>> {
        let mut all = Vec::new();
        for &syntax::Named { item: g, at } in &self.tree[names] {
            let (row, item) = (self.looks.row(g), Thing::Item(g));
            match row.kernel {
                Kernel::Unadmitted => {
                    return Err(DependsOnUnadmitted::UnfoldingOfIt { item }.at(at));
                }
                Kernel::Sealed(_) if !row.unfoldable && !self.looks.at_home(g) => {
                    return Err(Scope::UnfoldingOfWhatDoesNotUnfoldHere { definition: item }.at(at));
                }
                Kernel::Sealed(id) => {
                    let d = self.m.def_id(id);
                    self.m.type_text(d);
                    let face = self.m.face_of(d);
                    all.extend(self.m.greatest(face));
                }
                Kernel::Symbol(id) => all.push(self.m.symbol_id(id)),
                Kernel::Def(id) if row.kind == Kind::Def => {
                    if row.axiom || !self.looks.stands_by_its_signature(id) {
                        self.note(at, NoteKind::UnfoldsNothing, vec![item]);
                    }
                }
                _ => return Err(Scope::UnfoldingOfNoDefinition { item }.at(at)),
            }
        }
        let name = |p: &SymId| self.looks.name_of(Ref(Table::Def, self.m.outer_id(p.0).1));
        let mut named = Vec::from_iter(all.iter().map(|p| (name(p), *p)));
        named.sort_by(|p, q| segments(p.0).cmp(segments(q.0)));
        named.dedup();
        let all = Vec::from_iter(named.into_iter().map(|it| it.1));
        Ok(self.m.greatest_of(&all))
    }

    /// The context with these symbols assumed.
    pub fn unfolding(&mut self, cx: Cx, more: &[SymId]) -> Cx {
        if more.is_empty() {
            return cx;
        }
        let all = self.m.greatest_of(&[&self.symbols(cx), more].concat());
        let held = self.m.held_of(all.clone());
        let s = self.m.holding(held);
        self.lifts.forms.unfolded.push(all);
        let (cx, unfolded) = (self.face(cx, s), self.lifts.forms.unfolded.len() as u32);
        self.with_ambient(cx, |it| it.unfolded = unfolded)
    }

    fn in_a_form(&mut self, cx: Cx, psi: &[SymId]) -> Cx {
        let cx = self.mark_cx(cx, antt_tree::finding::Mark::Form);
        let cx = self.with_ambient(cx, |it| it.in_a_form |= !psi.is_empty());
        self.unfolding(cx, psi)
    }

    /// The symbols that are assumed here.
    pub fn symbols(&self, cx: Cx) -> Vec<SymId> {
        let at = (self.ambient(cx).unfolded as usize).checked_sub(1);
        at.map_or(Vec::new(), |k| self.lifts.forms.unfolded[k].clone())
    }

    pub fn conjunction(&mut self, all: &[SymId]) -> Tm {
        let all = Vec::from_iter(all.iter().map(|&p| self.mk(Node::Sym(p))));
        let both = all.into_iter().reduce(|a, b| self.mk(Node::And(a, b)));
        both.unwrap_or_else(|| self.mk(Node::Top))
    }

    /// The symbol of an abstract function or block.
    pub fn own_symbol(
        &mut self,
        d: DeclId,
        members: &[DeclId],
        guard: &[SymId],
    ) -> Res<Option<SymId>> {
        if !self.tree[d].sealing.opaque {
            return Ok(None);
        }
        let names = Vec::from_iter(members.iter().map(|&d| self.own_name(d)));
        let (prefix, names) = (&self.looks.around().prefix, names.join(","));
        let whole = format!("{prefix}{}", Made::Symbol(&names));
        let (bound, at) = (self.conjunction(guard), self.tree[members[0]].name.at);
        self.put_symbol(&whole, bound, at).map(Some)
    }

    /// The holder of the body, and the constant (s4 §4.14). Returns what stands for the function where it unfolds.
    pub fn put_sealed(
        &mut self,
        it: &Stated,
        body: Option<Tm>,
        guard: &[SymId],
        symbol: Option<SymId>,
    ) -> Res<(Kernel, Tm)> {
        let (whole, at, psi) = (
            self.whole_name(it.d),
            self.tree[it.d].name.at,
            self.conjunction(guard),
        );
        let (mut ty, mut body) = (it.ty, body);
        if !guard.is_empty() {
            let (x, proofs) = (self.m.name("ψ"), self.mk(Node::PrfSort(psi)));
            ty = self.m.out().pi(x, proofs, ty);
            body = body.map(|t| self.m.out().lam(Name(0), Binder::Proof(psi), t));
        }
        let body = body.map_or(Body::Late, Body::Defined);
        if !self.m.terms.hole(it.ty) {
            self.items.writer.begin_with(self.m, it.ty);
        }
        let mut holder = self
            .put_own(Role::Holder, &Made::Unfolding.below(&whole), ty, body, at)?
            .1;
        if !guard.is_empty() {
            let star = self.mk(Node::Star);
            holder = self.m.out().app(holder, &[star]);
        }
        let face = symbol.map_or(psi, |p| self.mk(Node::Sym(p)));
        let ty = self.mk(Node::Sub(it.ty, face, holder));
        Ok((
            Kernel::Sealed(
                self.put_own(Role::Declared, &whole, ty, Body::Sealed, at)?
                    .0,
            ),
            holder,
        ))
    }

    /// Which of the blocks' parameters a closed definition uses.
    pub fn uses(&mut self, shared: &Shared, ty: Tm, body: Tm) -> Option<Vec<bool>> {
        (!self.tree.blocks.is_empty()).then(|| self.uses_of(shared.len(), ty, body))
    }

    fn uses_of(&mut self, n: usize, ty: Tm, body: Tm) -> Vec<bool> {
        let ((pis, ty), (_, body)) = (self.beneath(ty, n), self.beneath(body, n));
        let mut used = vec![false; n];
        (self.free_in(ty).into_iter().chain(self.free_in(body)))
            .for_each(|x| used[n - 1 - x as usize] = true);
        for k in (0..n).rev() {
            let dom = self.m.terms.children(pis[k])[0];
            for x in if used[k] {
                self.free_in(dom)
            } else {
                Vec::new()
            } {
                used[k - 1 - x as usize] = true;
            }
        }
        used
    }

    fn is_twin(&self, d: DefId) -> bool {
        let name = self.looks.name_of(Ref(Table::Def, self.m.outer_id(d.0).1));
        Made::Abbrev.above(name).is_some()
    }

    pub fn is_short(&mut self, t: Tm) -> bool {
        self.is_shorthand(t, &mut { SHORTHAND }, None)
    }

    /// A body that says no more than its name does.
    fn is_shorthand(&mut self, t: Tm, left: &mut usize, mut met: Option<&mut Set<Tm>>) -> bool {
        self.m.meter.probe();
        if met.as_mut().is_some_and(|it| !it.insert(t)) {
            return true;
        }
        let terms = self.m.terms;
        *left = match left.checked_sub(terms.app(t).map_or(1, |it| it.1.len())) {
            Some(left) => left,
            None => return false,
        };
        let plain = match terms.node(t) {
            Node::Elim(..) | Node::Ext(..) | Node::ExtLam(_) => false,
            Node::Coe(_) | Node::FCoe(_) | Node::TCoe(..) => false,
            Node::HCom(_, [_, ..]) | Node::Cap(_, [_, ..]) | Node::Box(_, [_, ..]) => false,
            // (a typed binder's annotation)
            Node::Let(_, x, _) => terms.var(x) == Some(0) && terms.binder(t) == Name(0),
            Node::Def(d, _) => {
                self.looks
                    .row_of(Kernel::Def(self.m.outer_id(d.0).1))
                    .is_some()
                    || self.is_twin(d)
            }
            _ => true,
        };
        plain
            && terms
                .children(t)
                .iter()
                .all(|&c| self.is_shorthand(c, left, met.as_deref_mut()))
    }

    /// Whether the term names something private that has no body to show.
    fn names_what_is_hidden(&mut self, t: Tm, seen: &mut Set<Tm>) -> bool {
        self.m.deeper();
        if !seen.insert(t) {
            return false;
        }
        let row = item_named(self.m, t).and_then(|it| self.looks.row_of(it));
        let private = row.map(|g| self.looks.row(g).private);
        if let (Node::Def(d, _), None | Some(true)) = (self.m.node(t), private) {
            let open = !self.m.is_sealed(d);
            let body = open
                .then(|| self.m.body_text(d, antt_values::Held::NONE))
                .flatten();
            return body.is_none_or(|body| self.names_what_is_hidden(body, seen));
        }
        private == Some(true)
            || (self.m.terms.children(t).iter()).any(|&c| self.names_what_is_hidden(c, seen))
    }

    /// As far as the marks tell: a statement does not turn on its body.
    pub fn may_have_a_twin(&self, d: DeclId) -> bool {
        let it = self.tree[d].sealing;
        !(self.tree.blocks.is_empty() || it.opaque || it.axiom || self.sketch)
            && it.unfolding.is_empty()
    }

    /// Refuses if other modules see, in these terms of `d`, a value that they can neither write nor unfold (s3 §3.1). `line`: the terms are of its body, which
    /// is read under these symbols; whether other modules can assume them by naming `d`; and its type. `own`: the types of its private fields or siblings.
    pub fn shows_nothing_hidden(
        &mut self,
        d: DeclId,
        (all, own): (&[Tm], &[Tm]),
        line: Option<(&[SymId], bool, Tm)>,
    ) -> Res {
        if self.tree[d].private || self.looks.is_built() {
            return Ok(());
        }
        let (symbols, for_others) = line.map_or((&[][..], false), |it| (it.0, it.1));
        let mut known = Known {
            open: self.m.held_of(symbols.to_vec()),
            needs: Map::default(),
            forms: 0,
            types: false,
        };
        let opened = self.opened_for_others(if for_others { symbols } else { &[] });
        let mut needs = self.needs_to_show(all, &opened, Held::NONE, &mut known);
        if let Some((k, mut listed, added)) =
            self.looks.refusal_for_a_form().filter(|_| line.is_some())
        {
            listed.retain(|&g| !(added && self.opens_under(g, known.open)));
            let free = listed.iter().all(|&g| self.others_unfold(&[g]))
                && self.forms_are_strict_fields(d, all, &mut known);
            if !(free || listed.is_empty()) {
                return Err(Finding::new(self.tree[d].name.at, Matter::BySession(k)));
            }
        }
        if !needs.is_empty() {
            // (what antt fills in from such a type passes as the type does)
            let near = Vec::from_iter(all.iter().chain(own).copied().chain(line.map(|it| it.2)));
            let types = [own, &self.types_not_held(near, &opened, known.open)].concat();
            for it in self.needs_to_show(&types, &[], Held::NONE, &mut known) {
                needs.retain(|need| need.hidden != it.hidden);
            }
        }
        if !(for_others || needs.is_empty()) {
            // (whatever lets others assume the line has to meet what the line itself needs, by the check of the text too)
            let opened = self.opened_for_others(symbols);
            (known.needs, known.types) = (Map::default(), true);
            for met in self.needs_to_show(&[], &opened, Held::NONE, &mut known) {
                needs.retain(|it| met.symbol.is_some() && it.symbol != met.symbol);
            }
        }
        let Some(it) = needs.first() else {
            return Ok(());
        };
        let found = Scope::HiddenInWhatIsShown {
            declared: Thing::Decl(d),
            hidden: Thing::Item(it.hidden),
            through: it.through.map(Thing::Item),
            in_the_signature: line.is_none(),
            by_a_form: it.by_a_form,
            in_a_block: it.in_a_block,
            may_go_on_the_line: it.symbol.is_some() && (for_others || !symbols.is_empty()),
        };
        Err(found.at(self.tree[d].name.at))
    }

    #[expect(clippy::disallowed_methods, reason = "face_of has read the seal")]
    fn opens_under(&mut self, g: Item, open: Held) -> bool {
        match self.looks.row(g).kernel {
            Kernel::Sealed(id) => {
                let e = self.m.def_id(id);
                let face = self.m.face_of(e);
                (self.m.greatest(face)).all(|p| self.m.symbol_holds(open, p))
            }
            Kernel::Symbol(id) => {
                let p = self.m.symbol_id(id);
                self.m.symbol_holds(open, p)
            }
            _ => false,
        }
    }

    /// Whether no one has to open a form in the body of `d` that opens more than the line: each is a field whose type has one element at most and shows
    /// nothing hidden, and the signature has no form, which a print could not tell from those.
    #[expect(
        clippy::disallowed_methods,
        reason = "face_of has read the seal, and held_of the bounds"
    )]
    fn forms_are_strict_fields(&mut self, d: DeclId, body: &[Tm], known: &mut Known) -> bool {
        // (a constant is named by the first of a block)
        let (DeclKind::Function { ty: stated, .. }, true) =
            (self.tree[d].kind, d == self.tree.root())
        else {
            return false;
        };
        let fields = self.fields_that_are_constants(body);
        self.lifts
            .forms
            .constants
            .clone()
            .into_iter()
            .all(|(it, text)| {
                let Node::Def(e, _) = self.m.node(it) else {
                    return false;
                };
                if self.items.withdrawn.contains_key(&e) {
                    return true;
                }
                if self.find_text(stated, |t| t == text).is_some() {
                    return false;
                }
                let face = self.m.face_of(e);
                if (self.m.greatest(face)).all(|p| self.m.symbol_holds(known.open, p)) {
                    return true;
                }
                let (ty, top) = (self.m.type_text(e), self.empty_cx());
                fields.contains(&e)
                    && (self.needs_to_show(&[ty], &[], Held::NONE, known)).is_empty()
                    && {
                        let ty = self.eval(top, ty);
                        matches!(self.m.is_read(0, ty), Reads::One | Reads::AtMostOne)
                    }
            })
    }

    /// The definitions that are fields: beneath λs, `let`s and record values alone, at the variables of those λs.
    fn fields_that_are_constants(&mut self, all: &[Tm]) -> Vec<DefId> {
        // (with how many binders lie around, and the levels of the λs)
        let mut todo = Vec::from_iter(all.iter().map(|&t| (t, 0, Vec::new(), false)));
        let (mut found, mut seen) = (Vec::new(), Set::default());
        while let Some((t, depth, mut lams, field)) = todo.pop() {
            self.m.meter.walk(1 + lams.len() as u64);
            if !seen.insert((t, depth, lams.len(), field)) {
                continue;
            }
            let (head, args) = antt_values::data::spine(self.m.terms, t);
            match self.m.node(head) {
                Node::Lam(Binder::Term, it) if args.is_empty() => {
                    lams.push(depth);
                    todo.push((it, depth + 1, lams, field));
                }
                Node::Let(.., it) if args.is_empty() => todo.push((it, depth + 1, lams, field)),
                Node::The(_, it) if args.is_empty() => todo.push((it, depth, lams, field)),
                Node::Rec(_, fields) => {
                    todo.extend(fields.iter().map(|&it| (it, depth, lams.clone(), true)));
                }
                Node::Def(e, _) if field => {
                    let given = args
                        .iter()
                        .filter(|&&it| !matches!(self.m.node(it), Node::Star));
                    let given = given.map(|&it| self.m.terms.var(it));
                    let theirs = lams.iter().map(|level| Some(depth - 1 - level));
                    found.extend(given.eq(theirs).then_some(e));
                }
                _ => {}
            }
        }
        found
    }

    /// The definition or type that the node names, and its row, if this module declares it. (Another module has been held to the rule itself. What a text
    /// names of a module above, the scope pass holds.)
    fn named_here(&mut self, t: Tm) -> Option<(u32, Option<Item>)> {
        let it = item_named(self.m, t)?;
        let (table, id) = match it {
            Kernel::Def(id) => (Table::Def, id),
            Kernel::Sort(it) => (Table::Data, it.data),
            Kernel::Record(id) => (Table::Record, id),
            _ => return None,
        };
        (self.looks.is_declared_here(Ref(table, id))).then(|| (id, self.looks.row_of(it)))
    }

    /// The types to which these lead and that no rule holds: those of private definitions and of private fields, and the parts of private types.
    fn types_not_held(
        &mut self,
        mut todo: Vec<Tm>,
        opened: &[(DefId, Item)],
        open: Held,
    ) -> Vec<Tm> {
        for &(e, _) in opened {
            todo.push(self.m.type_text(e));
            todo.extend(self.m.body_text(e, open));
        }
        let (mut all, mut seen) = (Vec::new(), Set::default());
        while let Some(t) = todo.pop() {
            self.m.meter.walk(1);
            if self.m.terms.flags(t) & antt_values::SYM == 0 || !seen.insert(t) {
                continue;
            }
            todo.extend(self.m.terms.children(t));
            let Some((id, row)) = self.named_here(t) else {
                continue;
            };
            let (private, from) = (row.is_some_and(|g| self.looks.row(g).private), todo.len());
            match self.m.node(t) {
                Node::Def(e, _) => {
                    let under = row.map_or_else(|| self.m.face_of(e), |_| open);
                    let (ty, body) = (self.m.type_text(e), self.m.body_text(e, under));
                    // (what antt made has the types of what it was made for, but for a call's term and a `where` function, which are parts of a body)
                    let name = self.looks.name_of(Ref(Table::Def, id));
                    let made = row.is_none()
                        && ![".@call-", ".@where."].iter().any(|it| name.contains(it));
                    all.extend((private || made).then_some(ty));
                    todo.extend(body.into_iter().chain([ty]));
                }
                Node::Data(data, ..) => {
                    let data = self.m.data(data);
                    todo.extend(data.sorts.iter().flat_map(|it| &it.indices));
                    for con in &data.cons {
                        todo.extend(&con.indices);
                        for field in &con.fields {
                            match field {
                                Field::Ext(ty) => todo.push(*ty),
                                Field::Rec { doms, indices, .. } => {
                                    todo.extend(doms.iter().chain(indices))
                                }
                            }
                        }
                    }
                    all.extend(todo[from..].iter().filter(|_| private));
                }
                Node::Record(r, _) => {
                    for (k, &ty) in (0..).zip(&self.m.record(r).fields) {
                        let kind = (self.looks.field(id, k)).map(|g| self.looks.row(g).kind);
                        let shut = matches!(kind, Some(Kind::Field { public: false, .. }));
                        all.extend((private || shut).then_some(ty));
                        todo.push(ty);
                    }
                }
                _ => {}
            }
        }
        all
    }

    /// Whether it is a type or a family of types, as far as its type shows through abbreviations.
    fn gives_types(&mut self, e: DefId) -> bool {
        use Node::*;
        let mut ty = self.m.type_text(e);
        loop {
            self.m.meter.walk(1);
            ty = match self.m.node(ty) {
                Pi(_, it) | Let(.., it) | Lam(_, it) | App(it, _) | The(_, it) => it,
                Def(e, _) if let Some(it) = self.m.body_text(e, Held::NONE) => it,
                it => return matches!(it, Type(_)),
            }
        }
    }

    /// What these terms and the bodies of `opened` need beyond `held`, each once.
    #[expect(clippy::disallowed_methods, reason = "held_of has read the bounds")]
    fn needs_to_show(
        &mut self,
        all: &[Tm],
        opened: &[(DefId, Item)],
        held: Held,
        known: &mut Known,
    ) -> Vec<Need> {
        self.m.deeper();
        let (mut todo, mut seen, mut unfolded) = (all.to_vec(), Set::default(), Vec::new());
        let (mut needs, mut met) = (Vec::new(), Set::default());
        while let Some(t) = todo.pop() {
            self.m.meter.walk(1);
            if self.m.terms.flags(t) & antt_values::SYM == 0 || !seen.insert(t) {
                continue;
            }
            // (once a term is computed, the type that a `let` or an ascription states is gone)
            let stated = matches!(self.m.node(t), Node::Let(..) | Node::The(..));
            todo.extend(&self.m.terms.children(t)[usize::from(stated)..]);
            let Node::Def(e, _) = self.m.node(t) else {
                let row = known.types.then(|| self.named_here(t)).flatten();
                let row = row.and_then(|it| it.1);
                needs.extend(row.filter(|&g| self.looks.row(g).private).map(Need::never));
                continue;
            };
            if let Some((_, row)) = self.named_here(t) {
                let hidden = row.is_none_or(|g| self.looks.row(g).private);
                unfolded.extend(hidden.then_some((e, row)));
            }
        }
        unfolded.extend(opened.iter().map(|&(e, g)| (e, Some(g))));
        for (e, row) in unfolded {
            if !known.needs.contains_key(&e) {
                let its = self.needs_to_unfold(e, row, known);
                known.needs.insert(e, its);
            }
            for &it in &known.needs[&e] {
                self.m.meter.walk(1);
                let is_met = it.symbol.is_some_and(|p| self.m.symbol_holds(held, p));
                if !is_met && met.insert((it.symbol, it.hidden)) {
                    needs.push(it);
                }
            }
        }
        needs
    }

    /// Of a definition that is shown by its body: first what opens it, then what the body needs.
    #[expect(
        clippy::disallowed_methods,
        reason = "face_of has read the seal, and held_of the bounds"
    )]
    fn needs_to_unfold(&mut self, e: DefId, row: Option<Item>, known: &mut Known) -> Vec<Need> {
        let (face, mut needs) = (self.m.face_of(e), Vec::new());
        let face = Vec::from_iter(self.m.greatest(face));
        for &p in &face {
            if self.m.symbol_holds(known.open, p) {
                continue;
            }
            // (with no row it is the constant of a form, which others can open where they can assume its symbols)
            let all = match row {
                Some(g) => vec![g],
                None => self.looks.sealed_by(self.m.outer_id(p.0).1),
            };
            let first = all.iter().min_by_key(|g| self.looks.row(**g).private);
            let shut = first.filter(|_| row.is_some() || !self.others_unfold(&all));
            let shut = shut.filter(|_| row.is_some() || !self.names_what_opens(e, p));
            needs.extend(shut.map(|&g| Need {
                symbol: Some(p),
                by_a_form: row.is_none(),
                in_a_block: all.len() > 1,
                ..Need::never(g)
            }));
        }
        // (a type that stays shut is for the check of the text)
        let a_type = !known.types && row.is_some() && self.gives_types(e);
        if (a_type || known.forms == 0) && !needs.is_empty() {
            return if a_type { Vec::new() } else { needs };
        }
        let a_form = u32::from(row.is_none() && !face.is_empty());
        let (face, id) = (self.m.held_of(face), self.m.outer_id(e.0).1);
        match (self.m.body_text(e, face), row) {
            (Some(body), _) => {
                let row = row.filter(|_| !self.looks.name_of(Ref(Table::Def, id)).contains(".@"));
                known.forms += a_form;
                let within = self.needs_to_show(&[body], &[], face, known);
                known.forms -= a_form;
                needs.extend(within.into_iter().map(|it| Need {
                    through: it.through.or(row),
                    ..it
                }));
            }
            (None, Some(g)) if !(a_type || self.looks.stands_by_its_signature(id)) => {
                needs.push(Need::never(g));
            }
            _ => {}
        }
        needs
    }

    /// Whether a form names an `unfoldable pub` definition whose unfolding opens the symbol: in its term, or in its list if the text is at hand.
    #[expect(clippy::disallowed_methods, reason = "held_of has read the bounds")]
    fn names_what_opens(&mut self, form: DefId, p: SymId) -> bool {
        let face = self.m.face_of(form);
        let (mut todo, mut seen) = (Vec::from_iter(self.m.body_text(form, face)), Set::default());
        let mut named = Vec::new();
        for &(constant, text) in &self.lifts.forms.constants {
            if let (Node::Def(it, _), Text::Unfold(list, _)) =
                (self.m.node(constant), self.tree[text])
                && it == form
            {
                named.extend(self.tree[list].iter().map(|it| it.item));
            }
        }
        while let Some(t) = todo.pop() {
            self.m.meter.walk(1);
            if self.m.terms.flags(t) & antt_values::SYM == 0 || !seen.insert(t) {
                continue;
            }
            todo.extend(self.m.terms.children(t));
            match (self.m.node(t), self.named_here(t)) {
                (_, Some((_, Some(g)))) => named.push(g),
                (Node::Def(e, _), Some(_)) => todo.extend(self.m.body_text(e, Held::NONE)),
                _ => {}
            }
        }
        named.into_iter().any(|g| match self.looks.row(g).kernel {
            Kernel::Sealed(id) if self.others_unfold(&[g]) => {
                let e = self.m.def_id(id);
                let face = self.m.face_of(e);
                let face = self.m.held_of(Vec::from_iter(self.m.greatest(face)));
                self.m.symbol_holds(face, p)
            }
            _ => false,
        })
    }

    /// Whether other modules may unfold one of these, which one symbol seals.
    fn others_unfold(&self, all: &[Item]) -> bool {
        let open = |g: &Item| !self.looks.row(*g).private && self.looks.row(*g).unfoldable;
        all.iter().any(open)
    }

    /// The file's `pub` definitions that unfold under a line, but for those that are held to the rule themselves.
    fn opened_for_others(&mut self, line: &[SymId]) -> Vec<(DefId, Item)> {
        let (mut todo, mut all, mut met) = (line.to_vec(), Vec::new(), Set::default());
        while let Some(p) = todo.pop() {
            self.m.meter.walk(1);
            let sealed = self.looks.sealed_by(self.m.outer_id(p.0).1);
            if sealed.is_empty() || self.others_unfold(&sealed) {
                continue;
            }
            for g in sealed {
                if let (Kernel::Sealed(id), false) =
                    (self.looks.row(g).kernel, self.looks.row(g).private)
                {
                    all.push((self.m.def_id(id), g));
                }
            }
            todo.extend(self.m.bound_of(p).iter().filter(|&&q| met.insert(q)));
        }
        all
    }

    /// As far as the text tells.
    pub fn body_may_be_short(&self, d: DeclId) -> bool {
        let (tree, it) = (self.tree, self.tree[d]);
        let DeclKind::Function { clauses, .. } = it.kind else {
            return false;
        };
        let long = |t| matches!(tree[t], Text::Let { .. } | Text::Elim { .. });
        let short =
            |c: &syntax::Clause| c.wheres.is_empty() && self.find_text(c.body, long).is_none();
        (self.is_direct(d) || matches!(tree[clauses], [it] if !self.names_a_member(it.body)))
            && tree[clauses].iter().all(short)
    }

    /// A closed term of a group that may have a twin, with its solutions computed.
    pub fn computed_for_a_twin(&mut self, t: Tm) -> Tm {
        let empty = self.empty_cx();
        match self.lifts.for_a_twin && self.m.first_in_term(t).is_none() {
            true => self.with_computed_solutions(empty, t, false),
            false => t,
        }
    }

    /// A definition that unfolds everywhere, with its twin if it has one (s4 §4.12). `used`: none, if it can have none.
    pub fn put_plain(
        &mut self,
        it: &Stated,
        mut body: Tm,
        used: Option<&[bool]>,
    ) -> Res<(Kernel, Tm)> {
        let (whole, at) = (self.whole_name(it.d), self.tree[it.d].name.at);
        if let Some(used) = used.filter(|it| it.contains(&false) && self.has_lifted_nothing()) {
            let n = used.len();
            let ((pis, ty), (lams, own)) = (self.beneath(it.ty, n), self.beneath(body, n));
            let hides = |el: &mut Self| {
                !el.tree[it.d].private && el.names_what_is_hidden(own, &mut Set::default())
            };
            if self.is_short(own) && !hides(self) {
                let kept = Vec::from_iter((0..n).filter(|&k| used[k]));
                let moved = |el: &mut Self, t, from: usize, to: usize| {
                    let new = |l: u32| Some(kept.binary_search(&(l as usize)).ok()? as u32);
                    (el.m.renamed(t, [from as u32, to as u32], &new))
                        .expect("it names what is kept")
                };
                let text = own;
                let [mut ty, mut own] = [ty, own].map(|t| moved(self, t, n, kept.len()));
                for (to, &k) in kept.iter().enumerate().rev() {
                    let (x, dom) = (
                        self.m.terms.binder(pis[k]),
                        moved(self, self.m.terms.children(pis[k])[0], k, to),
                    );
                    let binder = self.binder_for(dom);
                    ty = self.m.out().pi(x, dom, ty);
                    own = self.m.out().lam(x, binder, own);
                }
                let twin = self
                    .put_own(
                        Role::Twin,
                        &Made::Abbrev.below(&whole),
                        ty,
                        Body::Defined(own),
                        at,
                    )?
                    .1;
                let args =
                    Vec::from_iter(kept.iter().map(|&k| self.mk(Node::Var((n - 1 - k) as u32))));
                let call = self.m.out().app(twin, &args);
                let call = (lams.iter().rev()).fold(call, |t, &lam| self.m.out().remake(lam, &[t]));
                let written = std::mem::replace(&mut body, call);
                (self.m).hold_always(antt_values::hold::Held::Unfolds([call, written, it.ty]));
                // (the kernel is asked unless the call unfolds to the very text)
                let asked = Question::Equal(call, written, it.ty);
                let short = self.beneath(own, kept.len()).1;
                let inner = self.beneath(call, n).1;
                let args = antt_values::data::spine(self.m.terms, inner).1;
                if self.m.instantiate(short, &args) != text
                    && !self.put_question(About::Dropped, &[], asked, at)?
                {
                    return Err(Finding::internal(
                        at,
                        "the short form of this abbreviation differs from what is written",
                    ));
                }
            }
        }
        let (wire, f) = self.put_own(Role::Declared, &whole, it.ty, Body::Defined(body), at)?;
        Ok((Kernel::Def(wire), f))
    }

    /// The sealed definition on which a head form is stuck.
    pub fn waits_on(&mut self, v: Val) -> Vec<Item> {
        let head = self.m.principal_of(v);
        match self.m.view(head) {
            View::Rigid(d, ..) if self.m.is_sealed(d) => {
                Vec::from_iter(self.looks.row_of(Kernel::Sealed(self.m.outer_id(d.0).1)))
            }
            _ => Vec::new(),
        }
    }

    /// The symbols that the form adds to those that hold.
    #[expect(clippy::disallowed_methods, reason = "the set was made by held_of")]
    fn opened_by(&mut self, cx: Cx, e: TmId, names: List<syntax::Named>) -> Res<Vec<SymId>> {
        let root = self.tree[self.tree.root()].kind;
        if self.ambient(cx).header != 0 || matches!(root, DeclKind::Open { defines: false, .. }) {
            return Err(NotYetSupported::UnfoldInOutsideADefinition.at(self.tree.at(e)));
        }
        let mut psi = self.guard(names)?;
        psi.retain(|&p| !self.m.symbol_holds(cx.k.held(), p));
        if psi.is_empty() {
            self.lifts.forms.idle.push(e);
        }
        Ok(psi)
    }

    /// A text that names share has been read in `cx` since the mark, to these terms. They serve all names if they leave nothing of their
    /// own open but forms that wait for what is older, or if the text makes a term and holes alone are open.
    pub fn first_reading(&mut self, text: TmId, cx: Cx, terms: &[Tm], since: Mark) -> First {
        let mut open = Vec::new();
        terms.iter().for_each(|&t| self.all_open(t, &mut open));
        open.retain(|&on| !self.born_before(since, on));
        open = Vec::from_iter(
            open.into_iter()
                .filter_map(|on| self.left_open_by(on, since)),
        );
        let theirs = |el: &mut Self| {
            let mut goals = Vec::new();
            for b in (since.blanks..el.mark().blanks).map(BlankId) {
                if el.is_open(b) && el.role(b) == Blanks::Hole {
                    el.open_in_value(el.m.row(b).ty, &mut goals);
                }
            }
            (open.iter()).all(|&on| {
                el.hangs_on_a_hole(on) || goals.contains(&on) && el.is_left_to_a_hole(on)
            })
        };
        let serves =
            open.is_empty() || self.sketch && self.makes_a_term(text).is_some() && theirs(self);
        let serves = self.serves_the_group(cx, text, serves);
        let causes = open.iter().map(|&on| self.cause_of(on));
        let open = causes.min_by_key(|&on| (self.hangs_on_a_hole(on), self.rank_in_words(on)));
        First {
            cx,
            text,
            serves,
            open,
            unsaid: self.first_unsaid(since, true),
            since,
        }
    }

    /// The first reading serves the next name: the calls that wait in it are made for all.
    pub fn serves_another(&mut self, first: First) {
        let all = self.lifts.calls_that_wait.iter_mut();
        let these = all.filter(|it| it.0.0 >= first.since.blanks);
        these.for_each(|it| it.2 = it.2.or(Some(first.since)));
    }

    /// What `b` stood for is `out`. A call that names share leaves nothing of its own open but calls that wait, which are held alike.
    pub fn still_serves(&mut self, b: BlankId, out: Out) -> Res {
        let find = |el: &Self, b| el.lifts.calls_that_wait.iter().position(|it| it.0 == b);
        let shared = find(self, b).map(|k| self.lifts.calls_that_wait[k]);
        let Some((_, t, Some(since))) = shared else {
            return Ok(());
        };
        if let Some(View::Blank(g, _)) = out.val.some().map(|v| self.m.view(v))
            && self.waits_for(g).is_none_or(|it| !it.is_empty())
        {
            self.lifts.calls_that_wait.push((g, t, None));
        }
        let mut open = Vec::new();
        self.all_open(out.tm, &mut open);
        for on in open {
            match on {
                _ if self.born_before(since, on) || self.hangs_on_a_hole(on) => {}
                On::Blank(g) if let Some(k) = find(self, g) => {
                    self.lifts.calls_that_wait[k].2 = Some(since)
                }
                _ => {
                    let on = self.cause_of(on);
                    return Err(self.read_again_while_open(t, on, ReadAgain::ForEachName));
                }
            }
        }
        Ok(())
    }

    /// Itself; of a form that waits, what is open or unread in it that was made since the mark; of a call, what it waits for.
    fn left_open_by(&mut self, on: On, since: Mark) -> Option<On> {
        let form = |el: &Self, on| {
            let mut all = el.lifts.forms_that_wait.iter();
            all.find(|it| on == On::Blank(it.0)).map(|it| it.1)
        };
        let call = |el: &Self, b| el.lifts.calls_that_wait.iter().any(|it| it.0 == b);
        if form(self, on).is_none() && !matches!(on, On::Blank(b) if call(self, b)) {
            return Some(on);
        }
        let (mut all, mut seen) = (vec![on], Vec::new());
        while let Some(on) = all.pop() {
            let behind = match on {
                On::Blank(b) => self.behind(b).zip(self.waits_for(b)),
                _ => None,
            };
            let looks = match on {
                On::Blank(b) if self.role(b) == Blanks::Instance || call(self, b) => {
                    self.waits_for(b)
                }
                _ => None,
            };
            let looks = looks.filter(|it| !it.is_empty());
            match (form(self, on), behind) {
                _ if self.born_before(since, on) || seen.contains(&on) => {}
