// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `antt info`'s fillings, held from outside (`antt_elab::fillings`). The promise of an answer: all its
//! changes, made together in the text asked about, give a text that elaborates to the same statuses
//! and the same kernel items. The driver checks that itself before it answers, by digests
//! (`fillings/tree.rs`). Here it is checked again in another way, with none of the driver's code.
//!
//! For each file of a library: the answer for the whole file, and for a few of its blanks that got a
//! text the answer asked at that blank alone. The text and the text with the answer's changes are
//! each elaborated with plain options (`session::check_path`: no fillings gathered, and no cache, where
//! the driver has one for the imports), and:
//!
//! - the changes stand by rising offset, none reaching into the next, on character boundaries;
//! - each text that the answer gives for a blank stands in one of the changes;
//! - no inserted text holds a `_` that is a blank (a binder `λ _. t` is none);
//! - an answer does not say "stopped" of a file that checks;
//! - the two sessions report the same declarations in the same order with the same statuses;
//! - they hold the same items in the same order of admission, each the same tree ([`Sessions`]).
//!
//! How two items are compared. No hash and no encoding: the two are walked side by side, node by
//! node. A binder's name does not count. A reference counts by the PLACE of what it refers to in its
//! session's order of admission ([`Places`]), so that nothing needs renaming: the definitions that the
//! elaborator numbers by metavariable (`f.@12`) get other numbers in an edited text, and two of them at
//! one place need only agree in the name before the number. The place is not the id. A candidate that
//! the kernel refuses uses an id up, and the kernel need not refuse as many candidates of the one text
//! as of the other. Every item of both sessions is compared, the imports' too, and of an item every
//! field that the kernel holds but the level parameters' names and its bookkeeping. Where two trees
//! part, they are walked again with two clauses of the promise (docs/tooling.md): a `let`'s value counts
//! for its variable, and the term that a `use` or `open` line of the file gives counts for the
//! definition that antt makes of it ([`Sessions::same_as_promised`]).
//!
//! It prints one line a tree: files, blanks by kind, how many got a text, how many were declined for
//! which reason, elaborations, seconds. What is declined is not a failure, and no count is pinned but one: a floor under
//! how many of `lib`'s blanks get a text ([`LIB_WITH_A_TEXT`]).
//! ANTT_ORACLE_SEED (default 1) seeds the choice of blanks; ANTT_ORACLE_JOBS (default 8) is how many
//! files are at work at a time; ANTT_ORACLE_TREES picks trees (lib, cubical, collections, seplogic) for the
//! ignored test.

use antt_elab::cst::{Expr, Item};
use antt_elab::elab::Blank;
use antt_elab::fillings::{self, Answer, Change, Request};
use antt_elab::hash::Set;
use antt_elab::session::kernel::judged;
use antt_elab::session::{Cache, CheckOptions, Checked, check_path};
use antt_terms::data::{ConDecl, DataDecl, FieldKind, Iota, PathCon, SortDecl};
use antt_terms::globals::{Def, DefBody};
use antt_terms::level::Level;
use antt_terms::record::RecordDecl;
use antt_terms::store::Limits;
use antt_terms::syntax::{Args, Fields, LevelArgs, Terms, Tm, TmId};
use antt_terms::{Globals, StackBudget};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::rc::Rc;

mod common;
#[path = "../../antt-elab/tests/common/internal.rs"]
mod internal;
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};

/// What a node carries besides its children and its binders' names, in terms that mean the same in
/// two sessions that admitted the same items in the same order.
#[derive(PartialEq, Debug)]
enum Carried {
    Nothing,
    /// a variable's index, a metavariable's number
    Number(u32),
    Level(Level),
    /// an item by its place among its kind ([`Places`]), a sort or constructor by its place in that, and
    /// the levels
    Item(u32, u32, Vec<Level>),
    /// field names
    Names(Vec<Arc<str>>),
    /// the extension's place in the binary's list, and the payload
    Literal(usize, Arc<[u8]>),
}

/// For each id of a session, the place of its item among the items of that kind which the session holds,
/// in the order of admission. `None` for an id that holds nothing: its candidate was not admitted, or its
/// item was withdrawn (the kernel never issues an id twice).
struct Places {
    defs: Vec<Option<u32>>,
    datas: Vec<Option<u32>>,
    records: Vec<Option<u32>>,
}

impl Places {
    fn of(g: &Globals) -> Places {
        fn places<T>(rows: antt_terms::published::Table<'_, T>) -> Vec<Option<u32>> {
            let mut next = 0..;
            let place = |row: Option<&T>| row.and_then(|_| next.next());
            rows.iter().map(place).collect()
        }
        Places {
            defs: places(g.defs()),
            datas: places(g.datas()),
            records: places(g.records()),
        }
    }
}

/// The place of the item with this id. It panics at an id that holds nothing: the kernel admits no item
/// that refers to one.
fn place(places: &[Option<u32>], id: u32) -> u32 {
    places[id as usize].expect("a reference to an id that holds nothing")
}

/// No wildcard and no `..`: a form, or a field of a form, that is added to the kernel does not compile
/// until it is decided here whether it counts. The `_` are children ([`Terms::children`] lists them) and
/// binders' names.
fn carried(ts: &Terms, at: &Places, form: Tm) -> Carried {
    let levels = |ls: LevelArgs| (0..ls.len()).map(|k| ts.level_arg(ls, k)).collect();
    let names = |fs: Fields| (0..fs.len()).map(move |k| ts.name_str(ts.field(fs, k).0));
    match form {
        Tm::Var(i) => Carried::Number(i.0),
        Tm::Meta(m) => Carried::Number(m.0),
        Tm::Type(l) => Carried::Level(ts.get_level(l)),
        Tm::Def(d, ls) => Carried::Item(place(&at.defs, d.0), 0, levels(ls)),
        Tm::CofSym(d) => Carried::Item(place(&at.defs, d.0), 0, Vec::new()),
        Tm::RecordTy(r, ls) => Carried::Item(place(&at.records, r.0), 0, levels(ls)),
        Tm::DataTy(s, ls) | Tm::Elim(s, ls) => {
            Carried::Item(place(&at.datas, s.data.0), s.sort, levels(ls))
        }
        Tm::PathCon(c, ls) => Carried::Item(place(&at.datas, c.data.0), c.con, levels(ls)),
        Tm::Con(c, _) => Carried::Item(place(&at.datas, c.data.0), c.con, Vec::new()),
        Tm::RecTy(fs) | Tm::Rec(fs) => Carried::Names(names(fs).collect()),
        Tm::Proj(_, f) => Carried::Names(vec![ts.name_str(f)]),
        Tm::Lit(l) => ts.with_lit(l, |l| Carried::Literal(l.ext.index(), l.bytes.clone())),
        Tm::IType | Tm::I0 | Tm::I1 | Tm::CofType | Tm::CofTop | Tm::CofBot | Tm::Prf => {
            Carried::Nothing
        }
        Tm::PrfType(_) | Tm::InS(_) | Tm::OutS(_) => Carried::Nothing,
        Tm::ExtApp(_) | Tm::Sys(_) | Tm::TCoe(_) | Tm::HCom(_) => Carried::Nothing,
        Tm::Spec(_) => Carried::Nothing,
        Tm::VIn(_) | Tm::VProj(_) | Tm::Box(_) | Tm::Cap(_) => Carried::Nothing,
        Tm::Lam(_, _) | Tm::Bind(_, _) | Tm::ILam(_, _) | Tm::CLam(_, _) => Carried::Nothing,
        Tm::Ext(_, _) | Tm::ExtLam(_, _) => Carried::Nothing,
        Tm::The(_, _) | Tm::App(_, _) | Tm::LamP(_, _) | Tm::ExtBody(_, _) => Carried::Nothing,
        Tm::CofEq(_, _) | Tm::CofAnd(_, _) | Tm::CofOr(_, _) => Carried::Nothing,
        Tm::Pi(_, _, _) | Tm::SubTy(_, _, _) => Carried::Nothing,
        Tm::Let(_, _, _, _) | Tm::Coe(_, _, _, _) | Tm::FCoe(_, _, _, _) | Tm::V(_, _, _, _) => {
            Carried::Nothing
        }
    }
}

/// An item taken apart: what is compared as it stands, written out, and its terms, each with a word
/// for a message.
struct Apart {
    plain: String,
    terms: Vec<(String, TmId)>,
}

impl Apart {
    fn run(&mut self, ts: &Terms, what: &str, run: Args) {
        for k in 0..run.len() {
            self.terms.push((format!("{what} {k}"), ts.arg(run, k)));
        }
    }

    /// The types go to the terms; gives the names.
    fn fields(&mut self, ts: &Terms, what: &str, fs: Fields) -> Vec<Arc<str>> {
        let each = (0..fs.len()).map(|k| {
            let (name, ty) = ts.field(fs, k);
            let name = ts.name_str(name);
            self.terms.push((format!("{what} {name}"), ty));
            name
        });
        each.collect()
    }
}

/// A definition's name, with `#` for the number if the elaborator numbered it (`f.@12`).
fn less_its_number(name: &str) -> String {
    match name.rsplit_once('.') {
        Some((of, _)) if antt_text::names::numbered_by_antt(name) => format!("{of}.#"),
        _ => name.to_string(),
    }
}

// In the three below every field is named, so that one added to the kernel's struct does not compile
// until it is decided here (but for a record's, which has private ones). A data or record declaration's id is shown as its place. The items are
// paired in order, so the places differ only if an id is not the index of its own row.

fn definition(d: &Def) -> Apart {
    let Def {
        name,
        level_params,
        level_names: _,
        ty,
        body,
        block: _,
        trace: _,
        mentions: _,
        admission,
        unfold_rank: _,
        home: _,
    } = d;
    let mut terms = vec![("type".to_string(), *ty)];
    if let DefBody::Checked(body) = body {
        terms.push(("body".to_string(), *body));
    }
    let name = less_its_number(name);
    Apart {
        plain: format!("{name}, {level_params} level parameters, {admission:?}"),
        terms,
    }
}

fn record(ts: &Terms, at: &Places, r: &RecordDecl) -> Apart {
    let RecordDecl {
        id,
        name,
        level_names: _,
        level_params,
        level,
        params,
        fields,
        formation_ty,
        block: _,
        trace: _,
        mentions: _,
        admission,
        ..
    } = r;
    let mut apart = Apart {
        plain: String::new(),
        terms: vec![("formation type".to_string(), *formation_ty)],
    };
    let params = apart.fields(ts, "parameter", *params);
    let fields = apart.fields(ts, "field", *fields);
    let place = place(&at.records, id.0);
    apart.plain = format!(
        "{name}, at place {place}, {level_params} level parameters, in {level:?}, parameters \
         {params:?}, fields {fields:?}, {admission:?}"
    );
    apart
}

fn data(ts: &Terms, at: &Places, d: &DataDecl) -> Apart {
    let DataDecl {
        id,
        block: _,
        trace: _,
        mentions: _,
        level,
        level_names: _,
        level_params,
        params,
        sorts,
        cons,
        admission,
        home: _,
    } = d;
    let mut apart = Apart {
        plain: String::new(),
        terms: Vec::new(),
    };
    let params = apart.fields(ts, "parameter", *params);
    let place = place(&at.datas, id.0);
    let mut plain = format!(
        "at place {place}, {level_params} level parameters, in {level:?}, parameters {params:?}, \
         {admission:?}"
    );
    for s in sorts {
        let SortDecl {
            name,
            nindices,
            formation_ty,
            elim_ty,
            cons,
        } = s;
        plain += &format!("; sort {name}, {nindices} indices, constructors {cons:?}");
        let terms = [
            ("formation type", formation_ty),
            ("eliminator's type", elim_ty),
        ];
        apart
            .terms
            .extend(terms.map(|(what, t)| (format!("{name}'s {what}"), *t)));
    }
    for c in cons {
        let ConDecl {
            name,
            sort,
            dims,
            path,
            fields,
            kinds,
            composes,
            target_indices,
            indexed_hyps,
            method_index,
            ctor_ty,
            ctor_tm,
            iota: Iota { lhs, rhs },
        } = c;
        let fields = apart.fields(ts, &format!("{name}'s field"), *fields);
        apart.run(ts, &format!("{name}'s target index"), *target_indices);
        let mut kinds_plain = Vec::new();
        for (k, kind) in kinds.iter().enumerate() {
            kinds_plain.push(match kind {
                FieldKind::Ext => "external".to_string(),
                FieldKind::Rec {
                    sort,
                    arity,
                    indices,
                } => {
                    apart.run(ts, &format!("{name}'s field {k}'s index"), *indices);
                    format!("recursive at sort {sort}, arity {arity}")
                }
            });
        }
        let mut faces = None;
        if let Some(p) = path {
            let PathCon {
                dims,
                boundary,
                sort_tm,
                fn_ty,
            } = p;
            faces = Some((dims.len(), boundary.iter().map(|b| b.0).collect::<Vec<_>>()));
            for (face, t) in boundary {
                apart.terms.push((format!("{name}'s face {face:?}"), *t));
            }
            let terms = [("sort instance", sort_tm), ("type as a constant", fn_ty)];
            apart
                .terms
                .extend(terms.map(|(what, t)| (format!("{name}'s {what}"), *t)));
        }
        let terms = [
            ("type", ctor_ty),
            ("term", ctor_tm),
            ("computation rule's left side", lhs),
            ("computation rule's right side", rhs),
        ];
        apart
            .terms
            .extend(terms.map(|(what, t)| (format!("{name}'s {what}"), *t)));
        plain += &format!(
            "; constructor {name} of sort {sort}, {dims} dimensions, fields {fields:?}, {kinds_plain:?}, \
             {composes:?}, indexed hypotheses {indexed_hyps}, method {method_index}, faces {faces:?}"
        );
    }
    apart.plain = plain;
    apart
}

/// Whether antt made the definition of this name of what a `use` or `open` line gives: `x.@generated` and
/// what stands below it. (`module.@generated` is made of a `module` line's parameters.)
fn made_of_a_line(name: &str) -> bool {
    let segments = Vec::from_iter(name.split('.'));
    (segments.windows(2)).any(|it| it[0] != "module" && it[1] == "@generated")
}

/// `carried`, of a node in the body of a definition, with these levels for the definition's parameters.
fn at_levels(carried: Carried, given: &[Level]) -> Carried {
    let there = |l: Level| {
        let (constant, summands) = l.summands();
        let start = Level::from_summands(constant, &[]).expect("a level");
        summands.iter().fold(start, |most, &(p, n)| {
            let n = u32::try_from(n).expect("a small level");
            most.max(&given[p.0 as usize].plus(n).expect("a small level"))
        })
    };
    match carried {
        Carried::Level(l) => Carried::Level(there(l)),
        Carried::Item(at, k, ls) => Carried::Item(at, k, ls.into_iter().map(there).collect()),
        it => it,
    }
}

/// A term, and the innermost [`Binder`] around it.
type Under = (TmId, usize);

struct Binder {
    around: usize,
    /// a number that its twin in the other session has too
    twin: usize,
    /// what its variable stands for: the value of a `let`, or an argument
    value: Option<Under>,
    /// in the body of a definition, what its level parameters stand for
    levels: Option<Rc<[Level]>>,
}

/// Two sessions side by side.
struct Sessions<'a> {
    base: &'a Globals,
    after: &'a Globals,
    /// `base`'s and `after`'s
    places: [Places; 2],
    /// the first id among the definitions that is the file's own, in each
    own_from: [u32; 2],
    /// the pairs of nodes that have been walked, or are waiting to be
    met: Set<(TmId, TmId)>,
}

impl<'a> Sessions<'a> {
    fn new(base: &'a Globals, after: &'a Globals) -> Sessions<'a> {
        Sessions {
            base,
            after,
            places: [Places::of(base), Places::of(after)],
            own_from: [u32::MAX; 2],
            met: Set::default(),
        }
    }

    fn of(base: &'a Checked, after: &'a Checked) -> Sessions<'a> {
        Sessions {
            own_from: [base.own_from[0], after.own_from[0]],
            ..Sessions::new(&base.globals, &after.globals)
        }
    }

    /// If `t`, in session `k`, is the definition made of a line of the file, at no more arguments than its body
    /// binds: the definition as it is named, its body under these binders, and the arguments, the last one first.
    fn call_of_a_line(&self, k: usize, mut t: TmId) -> Option<(Tm, TmId, Vec<TmId>)> {
        let g = [self.base, self.after][k];
        let (ts, mut arguments) = (g.terms(), Vec::new());
        while let Tm::App(f, x) = ts.get(t) {
            arguments.push(x);
            t = f;
        }
        let head @ Tm::Def(d, _) = ts.get(t) else {
            return None;
        };
        let def = (g.def(d)).filter(|it| d.0 >= self.own_from[k] && made_of_a_line(&it.name))?;
        let DefBody::Checked(body) = def.body else {
            return None;
        };
        let under = |body, _| match ts.get(body) {
            Tm::Lam(_, rest) => Some(rest),
            _ => None,
        };
        Some((head, arguments.iter().try_fold(body, under)?, arguments))
    }

    /// Whether the two terms are the same tree; if not, the two nodes at which they part.
    fn same_tree(&mut self, base: TmId, after: TmId) -> Result<(), String> {
        let (ts, us) = (self.base.terms(), self.after.terms());
        let [at, other_at] = &self.places;
        // (a list of what is left and no recursion: a term is as deep as its source nests)
        let mut todo = vec![(base, after)];
        while let Some((t, u)) = todo.pop() {
            if !self.met.insert((t, u)) {
                continue;
            }
            let (form, other) = (ts.get(t), us.get(u));
            let (carries, others) = (carried(ts, at, form), carried(us, other_at, other));
            let (kids, other_kids) = (ts.children(t), us.children(u));
            if std::mem::discriminant(&form) != std::mem::discriminant(&other)
                || carries != others
                || kids.len() != other_kids.len()
            {
                // (what was met on the way here was not walked to its end)
                self.met.clear();
                return Err(format!(
                    "{form:?} carrying {carries:?} with {} children, against {other:?} carrying \
                     {others:?} with {}",
                    kids.len(),
                    other_kids.len()
                ));
            }
            todo.extend(kids.into_iter().zip(other_kids));
        }
        Ok(())
    }

    /// Whether they are the same tree where the variable of a `let` is read as its value, and the definition made
    /// of a line as the line's term. (Not where both name that definition: then their arguments are compared.)
    fn same_as_promised(&self, base: TmId, after: TmId) -> bool {
        let both = [self.base.terms(), self.after.terms()];
        let outermost = |levels| Binder {
            around: 0,
            twin: 0,
            value: None,
            levels,
        };
        let mut binders = [vec![outermost(None)], vec![outermost(None)]];
        let carries = |k: usize, form, under: &Binder| {
            let it = carried(both[k], &self.places[k], form);
            match &under.levels {
                Some(given) => at_levels(it, given),
                None => it,
            }
        };
        let (mut todo, mut met) = (vec![[(base, 0), (after, 0)]], Set::new());
        while let Some(mut pair) = todo.pop() {
            let mut twins = [None; 2];
            for k in 0..2 {
                while let (Tm::Var(i), None) = (both[k].get(pair[k].0), twins[k]) {
                    let at = (0..i.0).fold(pair[k].1, |at, _| binders[k][at].around);
                    match binders[k][at].value {
                        Some(value) => pair[k] = value,
                        None => twins[k] = Some(binders[k][at].twin),
                    }
                }
            }
            if !met.insert(pair) {
                continue;
            }
            let calls = [0, 1].map(|k| {
                let (head, body, arguments) = self.call_of_a_line(k, pair[k].0)?;
                Some((carries(k, head, &binders[k][pair[k].1]), body, arguments))
            });
            let of_one =
                matches!(&calls, [Some(a), Some(b)] if a.0 == b.0 && a.2.len() == b.2.len());
            if !of_one && calls.iter().any(Option::is_some) {
                for (k, call) in calls.into_iter().enumerate() {
                    let Some((Carried::Item(_, _, levels), body, arguments)) = call else {
                        continue;
                    };
                    let levels: Option<Rc<[Level]>> = Some(levels.into());
                    binders[k].push(outermost(levels.clone()));
                    for x in arguments.into_iter().rev() {
                        binders[k].push(Binder {
                            around: binders[k].len() - 1,
                            value: Some((x, pair[k].1)),
                            ..outermost(levels.clone())
                        });
                    }
                    pair[k] = (body, binders[k].len() - 1);
                }
                todo.push(pair);
                continue;
            }
            if twins != [None; 2] {
                if twins[0] != twins[1] {
                    return false;
                }
                continue;
            }
            let forms = [0, 1].map(|k| both[k].get(pair[k].0));
            let carried = [0, 1].map(|k| carries(k, forms[k], &binders[k][pair[k].1]));
            let kids = [0, 1].map(|k| both[k].children_under(pair[k].0));
            if std::mem::discriminant(&forms[0]) != std::mem::discriminant(&forms[1])
                || carried[0] != carried[1]
                || kids[0].len() != kids[1].len()
            {
                return false;
            }
            for (&one, &other) in kids[0].iter().zip(&kids[1]) {
                let first = binders[0].len();
                todo.push([0, 1].map(|k| {
                    let (kid, more) = [one, other][k];
                    let under = (0..more as usize).fold(pair[k].1, |around, j| {
                        let value = match forms[k] {
                            Tm::Let(_, _, it, _) => Some((it, around)),
                            _ => None,
                        };
                        binders[k].push(Binder {
                            around,
                            twin: first + j,
                            value,
                            levels: binders[k][around].levels.clone(),
                        });
                        binders[k].len() - 1
                    });
                    (kid, under)
                }));
            }
        }
        true
    }

    /// Puts into `moved`, in words, whatever differs between the two items at one place.
    fn same_item(&mut self, kind: &str, base: Apart, after: Apart, moved: &mut Vec<String>) {
        let words = |a: &Apart| a.terms.iter().map(|t| t.0.clone()).collect::<Vec<_>>();
        if base.plain != after.plain || words(&base) != words(&after) {
            let (terms, now) = (base.terms.len(), after.terms.len());
            moved.push(format!(
                "{kind} {} ({terms} terms)\n  became {} ({now} terms)",
                base.plain, after.plain
            ));
            return;
        }
        for ((what, t), (_, u)) in base.terms.into_iter().zip(after.terms) {
            if let Err(parted) = self.same_tree(t, u)
                && !self.same_as_promised(t, u)
            {
                moved.push(format!("{kind} {}: its {what} moved: {parted}", base.plain));
            }
        }
    }

    /// Every item that is not the same in both, in words.
    fn moved(&mut self) -> Vec<String> {
        let (g, h) = (self.base, self.after);
        let held = |g: &Globals| {
            (
                g.defs().iter().flatten().count(),
                g.datas().iter().flatten().count(),
                g.records().iter().flatten().count(),
            )
        };
        if held(g) != held(h) {
            let first = (g.defs().iter().flatten().zip(h.defs().iter().flatten()))
                .find(|(d, e)| less_its_number(&d.name) != less_its_number(&e.name))
                .map(|(d, e)| format!("{} against {}", d.name, e.name));
            return vec![format!(
                "{:?} definitions, data and record declarations became {:?}; the first two definitions \
                 at one place with different names: {first:?}",
                held(g),
                held(h)
            )];
        }
        let mut moved = Vec::new();
        for (d, e) in g.defs().iter().flatten().zip(h.defs().iter().flatten()) {
            self.same_item("definition", definition(d), definition(e), &mut moved);
        }
        for (d, e) in g.datas().iter().flatten().zip(h.datas().iter().flatten()) {
            let [at, other_at] = &self.places;
            let (d, e) = (data(g.terms(), at, d), data(h.terms(), other_at, e));
            self.same_item("data declaration", d, e, &mut moved);
        }
        for (r, s) in g
            .records()
            .iter()
            .flatten()
            .zip(h.records().iter().flatten())
        {
            let [at, other_at] = &self.places;
            let (r, s) = (record(g.terms(), at, r), record(h.terms(), other_at, s));
            self.same_item("record declaration", r, s, &mut moved);
        }
        moved
    }
}

/// The file elaborated with plain options.
fn plainly(path: &Path, text: &str, stack: StackBudget) -> Checked {
    let limits = Limits::on(stack);
    check_path(path, text, CheckOptions::under(limits))
}

/// `text` with the changes made, and where their inserted texts lie in it; or what is wrong with the
/// changes.
fn made(text: &str, changes: &[Change]) -> Result<(String, Vec<std::ops::Range<usize>>), String> {
    // `free_from`: where the text that no change has touched yet begins
    let (mut edited, mut ranges, mut free_from) = (String::new(), Vec::new(), 0);
    for (k, c) in changes.iter().enumerate() {
        let from = c.offset as usize;
        let to = from + c.delete as usize;
        if from < free_from || (k > 0 && c.offset <= changes[k - 1].offset) {
            return Err(format!(
                "change {k} does not stand after the one before it: {c:?}"
            ));
        }
        if to > text.len() || !text.is_char_boundary(from) || !text.is_char_boundary(to) {
            return Err(format!(
                "change {k} does not lie on characters of the text: {c:?}"
            ));
        }
        edited += &text[free_from..from];
        ranges.push(edited.len()..edited.len() + c.insert.len());
        edited += &c.insert;
        free_from = to;
    }
    edited += &text[free_from..];
    Ok((edited, ranges))
}

/// Everything in which `answer`, given for `text`, whose plain elaboration is `base`, breaks its promise.
fn broken(
    path: &Path,
    text: &str,
    base: &Checked,
    answer: &Answer,
    stack: StackBudget,
) -> Vec<String> {
    if let Some(stopped) = &answer.stopped {
        return match &base.stopped {
            None => vec![format!(
                "the answer says that the file stopped, and it checks: {}",
                stopped.why
            )],
            Some(_) => Vec::new(),
        };
    }
    let (edited, ranges) = match made(text, &answer.changes) {
        Ok(made) => made,
        Err(why) => return vec![why],
    };
    let mut broken = Vec::new();
    for f in &answer.fillings {
        let Ok(given) = &f.outcome else { continue };
        let written = match f.blank {
            Blank::Underscore => given.clone(),
            Blank::Implicit | Blank::Field => format!(" = {given}}}"),
        };
        if !answer.changes.iter().any(|c| c.insert.contains(&written)) {
            let at = f.at.start;
            broken.push(format!(
                "the text given for the blank at byte {at} is in no change: {given}"
            ));
        }
    }
    if ranges.is_empty() {
        return broken;
    }
    if fillings::edited(text, &answer.changes) != edited {
        broken.push("fillings::edited makes the changes otherwise than they say".to_string());
    }
    match antt_elab::parse_file(&edited, stack) {
        Err(e) => broken.push(format!(
            "the edited text does not parse: {}",
            e.message.finding()
        )),
        Ok((toks, cst)) => {
            for e in cst.exprs() {
                let Expr::Seq(items) = e else { continue };
                for item in items {
                    if let Item::Underscore(t) = item
                        && let at = toks.span(*t).start as usize
                        && ranges.iter().any(|r| r.contains(&at))
                    {
                        broken.push(format!(
                            "an inserted text holds a blank, at byte {at} of the edited text"
                        ));
                    }
                }
            }
        }
    }
    let after = plainly(path, &edited, stack);
    if let (None, Some(e)) = (&base.stopped, &after.stopped) {
        broken.push(format!("the edited text stops: {}", e.render(&edited)));
    }
    let statuses = |c: &Checked| -> Vec<(String, &'static str)> {
        (c.decls.iter())
            .map(|d| (d.name.clone(), d.status.name()))
            .collect()
    };
    let (before, now) = (statuses(base), statuses(&after));
    if before != now {
        let first = (before.iter().zip(&now)).find(|(a, b)| a != b);
        broken.push(format!(
            "{} declarations became {}; the first that moved: {first:?}",
            before.len(),
            now.len()
        ));
    }
    broken.extend(Sessions::of(base, &after).moved());
    broken
}

/// xorshift64*, seeded by a number and a word.
struct Rng(u64);

impl Rng {
    fn new(seed: u64, word: &str) -> Rng {
        let mut h = 0xcbf2_9ce4_8422_2325 ^ seed.wrapping_mul(0x9E37_79B9_7F4A_7C15);
        for b in word.bytes() {
            h = (h ^ u64::from(b)).wrapping_mul(0x0100_0000_01b3);
        }
        Rng(h | 1)
    }

    /// Uniform in 0..n (n > 0).
    fn below(&mut self, n: usize) -> usize {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        (self.0.wrapping_mul(0x2545_F491_4F6C_DD1D) % n as u64) as usize
    }
}

/// What the line of a tree counts.
#[derive(Default)]
struct Tally {
    files: usize,
    blanks: BTreeMap<&'static str, usize>,
    with_a_text: usize,
    declined: BTreeMap<&'static str, usize>,
    /// blanks asked at alone, and how many of those answers held a text
    asked_alone: usize,
    alone_with_a_text: usize,
    elaborations: u64,
    /// the file that took longest, and its seconds
    slowest: (f64, String),
    failures: Vec<String>,
}

impl Tally {
    fn add(&mut self, other: Tally) {
        self.files += other.files;
        self.with_a_text += other.with_a_text;
        self.asked_alone += other.asked_alone;
        self.alone_with_a_text += other.alone_with_a_text;
        self.elaborations += other.elaborations;
        if other.slowest.0 > self.slowest.0 {
            self.slowest = other.slowest;
        }
        self.failures.extend(other.failures);
        for (mine, theirs) in [
            (&mut self.blanks, other.blanks),
            (&mut self.declined, other.declined),
        ] {
            for (kind, n) in theirs {
                *mine.entry(kind).or_default() += n;
            }
        }
    }
}

/// One file: the answer for the whole of it, then the answers at `places` of its blanks that got a text.
/// The driver loads the file's imports from `cache`, on trust: it elaborates the file tens of times, and
/// the imports are not what is tested.
fn one_file(
    path: &Path,
    shown: &str,
    places: usize,
    seed: u64,
    cache: &Path,
    stack: StackBudget,
) -> Tally {
    let started = std::time::Instant::now();
    let text = std::fs::read_to_string(path).unwrap_or_else(|e| panic!("{shown}: {e}"));
    let ask = |at: Option<u32>| {
        fillings::answer(&Request {
            path,
            text: &text,
            at,
            limits: Limits::on(stack),
            natives: Default::default(),
            cache: Some(Cache {
                dir: cache.to_path_buf(),
                threads: 0,
            }),
            rounds: fillings::ROUNDS,
        })
    };
    let mut tally = Tally {
        files: 1,
        ..Tally::default()
    };
    let base = plainly(path, &text, stack);
    tally.failures.extend(internal::in_checked(shown, &base));
    let whole = ask(None);
    tally.elaborations += u64::from(whole.elaborations);
    let fail = |asked: &str, broken: Vec<String>| {
        broken
            .into_iter()
            .map(move |b| format!("{shown}, asked {asked}: {b}"))
            .collect::<Vec<_>>()
    };
    tally.failures.extend(fail(
        "about the whole file",
        broken(path, &text, &base, &whole, stack),
    ));
    let mut written: Vec<u32> = Vec::new();
    for f in &whole.fillings {
        let kind = match f.blank {
            Blank::Underscore => "_",
            Blank::Implicit => "implicit arguments",
            Blank::Field => "implicit fields",
        };
        *tally.blanks.entry(kind).or_default() += 1;
        match &f.outcome {
            Ok(_) => written.push(f.ask),
            Err(why) => *tally.declined.entry(why.kind()).or_default() += 1,
        }
    }
    tally.with_a_text = written.len();
    written.sort_unstable();
