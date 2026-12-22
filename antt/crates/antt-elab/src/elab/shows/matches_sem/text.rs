





















                                    before_the_next_explicit: reached < skeleton.len(),
                                    here: here.map(|b| el.named_implicit(b)).collect(),
                                    implicit: named,
                                    in_the_match: None,
                                    nth: reached + 1,
                                    of,
                                    of,
                                    written: named,
                                false => Finding::PatternNamesNoImplicit {
                                true => Finding::ImplicitNamedAgain {
                                },
                                },
                            "what a `pattern abbrev` stands for takes too many steps to write out";
                            .cut_short(CutShort::AtACeiling);
                            .filter_map(|k| skeleton[k].as_ref());
                            .limited_by(Some(Limit::Steps))
                            .take_while(|k| binders[*k] != Plicity::Explicit)
                            el.toks.span(x.tok),
                            match again {
                            return Err(e);
                            },
                        ));
                        .find(|k| skeleton[*k].as_ref().is_some_and(|b| el.fits(*x, b)));
                        .take_while(|k| binders[*k] != Plicity::Explicit)
                        // (the words have not had the steps to write it out)
                        // (told as the elaborator tells it of a clause whose patterns are all names)
                        after: explicit.len(),
                        after: explicit.len(),
                        explicit.push(pattern_within(el, data, names, p, *span)?);
                        if let Some(e) = el.in_other_brackets(*x, here.clone(), true) {
                        let (named, of) = (el.named_label(*x), el.named_at(written.name));
                        let again = scan::names_again(el, &pats[..nth], *x, passed);
                        let here = (cursor..skeleton.len())
                        let passed = &skeleton[..reached.min(skeleton.len())];
                        let reached = explicit_from(cursor).unwrap_or(skeleton.len());
                        let short = ElabError::new(ElabErrorKind::ResourceLimit, *span, what);
                        let what =
                        name_at: el.toks.span(x.tok),
                        name_at: el.toks.span(x.tok),
                        passed_over: false,
                        passed_over: x.tok.is_inserted(),
                        pat: pattern(el, data, &mut names, p)?,
                        pat: pattern(el, data, names, p)?,
                        positions: positions_of_a_pattern(el, data, cands, *x)?,
                        positions: vec![Some(position)],
                        return Err(crate::elab::shows::error::ElabError::of(
                        return short
                        return why;
                        use crate::matter::type_mismatch::Finding;
                        }
                    (skeleton.iter()).position(|y| y.as_ref().is_some_and(|y| y.name == x))
                    .filter(|p| matches!(binders.get(*p), Some(Plicity::Explicit) | None))
                    .nth(n),
                    ArgPat::Explicit(p) => {
                    ArgPat::Named(x, p) => named.push(Named {
                    cursor = explicit_from(cursor).map_or(skeleton.len(), |k| k + 1);
                    cursor = position + 1;
                    ElabError::of(*span, why)
                    explicit.push(pattern(el, data, &mut names, p)?);
                    if let PatHead::Def(_) = con {
                    if let Some(why) = el.patterns_unwritten.clone().filter(|it| !it.at_a_limit()) {
                    let found = (cursor..skeleton.len())
                    let Some(position) = found else {
                    let why = unsupported::Finding::PatternOnAConstructorBeingDeclared;
                    named.push(Named {
                    }
                    }
                    }
                    }),
                    });
                    };
                &callees,
                &data,
                &mut calls_so_far,
                &mut marked,
                &mut table,
                .collect(),
                .collect::<EResult<_>>()?,
                .collect::<EResult<Vec<_>>>()?;
                .expect("a tuple pattern has parts");
                .map(|(x, a)| (positions(el, data, cands, x), argument(el, data, names, a)))
                .map(|p| pattern_within(el, data, names, p, within))
                .map(|p| pattern_within(el, data, names, p, within))
                .or_else(|| locals.get(&id).copied())
                .reduce(Span::join)
                _ => CallArg::Other,
                ArgPat::Explicit(p) => {
                ArgPat::Named(x, p) => {
                args[column] = argument(el, data, &names, spelled);
                at,
                at: *span,
                at: clause.span,
                at: el.toks.span(*x),
                body: body_of(el, m.ast, &table.names[k], clause.body),
                calls,
                clause,
                cons: candidates(data, cands),
                el,
                explicit,
                explicit: explicit.into(),
                f,
                id: ClauseId(clauses_so_far),
                j,
                k,
                labels: Labels::places(),
                let marked = &mut |h: &Head| marked(h, ast.span(a));
                let spelled = scan::spell_where(ast, a, &binder, marked);
                m.ast,
                match a {
                MemoPos::Explicit(n) => (0..)
                MemoPos::Named(x) => {
                MemoPos::Shared(p) => Some(p),
                name: number(el, names, *x),
                named,
                named: named.into(),
                nodes[column] = Some(a);
                parts: parts.into(),
                return (of == g.0).then_some(k);
                return refused(|| {
                scan::binders_of(p, &mut bound);
                scan::self_call_args(ast, &text, t, f.name, f.skeleton)?,
                Some(Some(_)) => CallArg::Blank,
                table.columns.push(position);
                taken += 1;
                }
                }
                }
                }
                });
            && (named_by(el, &names, *x).is_some() || locals.contains_key(x))
            && let Tm::Head(Head::Local(x)) = ast.get(*x)
            (_, Some(true)) => Plicity::Constraint,
            (fields.iter()).position(|f| f.implicit.as_ref().is_some_and(|b| el.fits(label, b)))
            (names.iter().copied().find(|t| el.binder_id(*t) == id))
            (None, _) => Plicity::Explicit,
            (Some(_), _) => Plicity::Implicit,
            ))
            );
            ..
            ..
            ..
            ..
            .collect()
            .collect();
            .map(|a| argument(el, data, names, a))
            .map(|p| match skeleton.get(*p) {
            // (an argument beyond the columns is applied to the call's result, and is no part of the call's text)
            args,
            at: *span,
            at: *span,
            at: ast.span(t),
            at: el.toks.span(*h),
            at: el.toks.span(*x),
            at: m.at,
            at: within,
            binders,
            binders,
            binders,
            binders: s.binders.clone(),
            CallArg::Tuple(each(parts).into(), its)
            cands,
            cases,
            ClauseLhs::Alias => &[],
            ClauseLhs::Patterns { pats, .. } => pats,
            clauses: translated,
            clauses_so_far += 1;
            columns,
            columns: s.table.columns.clone(),
            con: PatHead::As(_, none),
            con: PatHead::Con(none),
            cons: candidates(data, cands),
            determined: true,
            explicit,
            explicit,
            explicit,
            explicit: each(explicit).into(),
            field: std::rc::Rc::new(Pat::Variable {
            for a in pats {
            for ArgPat::Explicit(p) | ArgPat::Named(_, p) in cases.iter().flat_map(|c| &c.pats) {
            head = *f;
            hypothesis: (el.text(*h) != "_").then(|| number(el, names, *h)),
            id: CallId(*calls_so_far),
            id: FunctionId(i as u32),
            if let Some((of, k)) = el.toks.field_of(label.tok) {
            if let Some(column) = position.and_then(|p| columns.iter().position(|c| *c == p)) {
            labels: labels(el, written).with_a_rest(written.rest),
            labels: Labels::places(),
            left,
            let (mut explicit, mut named) = (Vec::new(), Vec::new());
            let (PatHead::Con(cands) | PatHead::As(_, cands)) = con else {
            let at = (parts.iter().map(Pat::at))
            let calls = calls_of(
            let fields = &data.constructors_of_any(*g)?.fields;
            let its = (written.as_ref()).map_or(Labels::places(), |written| labels(el, written));
            let mut bound = Vec::new();
            let parts = (ps.iter())
            let position = match at {
            locals.extend(bound.into_iter().map(|t| (el.binder_id(t), t)));
            match a {
            mut table,
            name: m.name,
            name: number(el, names, *x),
            named,
            named: (std::mem::take(named).into_iter())
            None => CallArg::Local,
            of: FunctionId(j as u32),
            parts: (ps.iter())
            parts: Vec::new().into(),
            Pat::Con {
            Pat::Tuple {
            return;
            scrut: Some(x),
            skeleton,
            skeleton: m.skeleton,
            Some((
            Some(n) => CallArg::Variable(PatVar(n as u32), *applied as usize),
            Some(Plicity::Constraint) => {}
            Some(Plicity::Explicit) | None => {
            Some(Plicity::Implicit) => table.columns.push(position),
            span,
            span,
            translated.push(Clause {
            ty: m.ty,
            }
            }
            }
            }
            }
            }
            }
            }
            })
            }),
            });
            };
            };
        && cases.is_empty()
        && let Some(y) = named_by(el, names, *id)
        && let Tm::Head(Head::Local(id)) = ast.get(*s)
        && motives.is_empty()
        (cands.iter().filter_map(|g| data.constructors_of_any(*g))).flat_map(|c| &c.fields);
        (std::mem::take(parts).into_iter())
        *calls_so_far += 1;
        ..
        .collect()
        .collect()
        .collect();
        .collect();
        .collect::<EResult<Vec<_>>>()?;
        .filter_map(|n| n.positions[0])
        .map(|(k, name)| match (name, proofs.get(k)) {
        .map(|(m, s)| Callee {
        .map(|g| {
        .map(|m| shape(el, &data, m))
        .map(|p| p + 1)
        .map(|t| (label(el, el.name(*t)), el.toks.span(*t)))
        .max()
        .unwrap_or(0);
        // (`{x = p}` is the next implicit binder named `x`, and none beyond the next explicit one: spec §4.11)
        // a column that the call leaves out: an implicit one is a blank, an explicit one is the η-expansion's
        ArgSpelling::Binder(tok, applied) => match names.iter().position(|t| t == tok) {
        ArgSpelling::Blank => CallArg::Blank,
        ArgSpelling::Con {
        ArgSpelling::Marked(it, args) => it.spelled(&each(args)),
        ArgSpelling::Other => CallArg::Other,
        ArgSpelling::Tuple(parts, written) => {
        ast::Pat::Anon(t) => Pat::blank(el.toks.span(*t)),
        ast::Pat::Con {
        ast::Pat::Con {
        ast::Pat::Con { con, span, pats } => {
        ast::Pat::Hyp(x, h) => Pat::WithHypothesis {
        ast::Pat::Record(span, written, ps) => Pat::Tuple {
        ast::Pat::Tuple(ps) => {
        ast::Pat::Tuple(ps) if ps.is_empty() => Pat::Blank {
        ast::Pat::Var(x) => Pat::Variable {
        binders,
        calls.push(Call {
        calls: Vec::new(),
        cases,
        clauses,
        columns: Vec::new(),
        explicit,
        first_clause: 0,
        for (at, a) in written {
        for (k, (clause, (explicit, named))) in m.clauses.iter().zip(left).enumerate() {
        for (nth, a) in pats.iter().enumerate() {
        if let Tm::Elim {
        left,
        left.push((explicit, named));
        let (mut explicit, mut named) = (Vec::new(), Vec::new());
        let binder = |id: ast::BinderId| {
        let Callee {
        let function = Function {
        let mut args: Vec<CallArg<Kernel>> = (columns.iter())
        let mut cursor = 0;
        let mut head = t;
        let mut names = Vec::new();
        let mut nodes: Vec<Option<TmRef>> = vec![None; columns.len()];
        let mut translated = Vec::with_capacity(m.clauses.len());
        let pats: &[ArgPat] = match &clause.lhs {
        let read = (callees.iter().enumerate()).find_map(|(j, f)| {
        let Shape {
        let Some((j, callee, written)) = read else {
        match binders.get(position) {
        motives,
        names.len() - 1
        names.push(tok);
        names: Vec::with_capacity(clauses.len()),
        None => FieldLabel::Word(f),
        out.push((function, table));
        position += 1;
        proofs,
        return Body::ElimOfNoCase(y);
        return Ok(found);
        scrut: Some(s),
        skeleton,
        Some(k) => FieldLabel::Place(k as usize),
        table,
        table.calls.push(t);
        table.first_clause = clauses_so_far;
        table.names.push(names);
        table.written.push(nodes);
        while let Tm::App(f, _) = ast.get(head) {
        written: Vec::new(),
        {
        |from: usize| (from..skeleton.len()).find(|k| binders[*k] == Plicity::Explicit);
        }
        }
        }
        }
        }
        }
        }
        }
        }
        } = ast.get(head)
        } = callee;
        } = shape;
        } => CallArg::Con {
        } if none.is_empty() => Pat::Tuple {
        } if none.is_empty() => pattern_within(el, data, names, p.within_its_name(), *span)?,
        })
        })
        })
        });
        });
        },
        },
        },
        },
        },
        },
        },
        };
        };
        };
        };
    (cands.iter().filter(|g| data.con_ref(**g).is_some()))
    (el.in_other_brackets(label, binders, true)).map_or(Ok(found), Err)
    (written.iter())
    // (`ArgSpelling` frees itself by a loop of its own, so its parts are taken out and not moved out)
    // (recurses once for each level at which a call's argument nests constructors and tuples)
    // (recurses once for each level at which patterns nest)
    // 3.8: the binders up to the last explicit one that has a pattern, and those after it up to the last that some clause writes by name
    // the next explicit binder from `from` on: a proof's is never written
    // what a call of each member is read by
    // what the cases of an `elim` on a variable of the clause bind, or on another such variable (12.6)
    /// for each call, and each column: the node of the argument as the call writes it; none where it leaves the column out
    /// for each call, by its `CallId`: the node of the whole application
    /// for each clause, the tokens of the names that its left-hand side binds: `PatVar(n)` is the n-th
    /// the `ClauseId` of the function's first clause
    /// the arena that its clauses' bodies point into: each member of a `mutual` block has its own
    /// the position among the signature's binders of each column
    /// the position among the signature's binders of each column (3.8)
    /// the signature's binders: each implicit one, none for an explicit one
    /// which of the signature's binders are proofs `[φ]`
    ast: &ast::Ast,
    binders: Vec<Plicity>,
    binders: Vec<Plicity>,
    Body, Call, CallArg, CallId, Clause, ClauseId, FieldLabel, Function, FunctionId, Labels, Named,
    Body::Term
    callees: &[Callee<'_>],
    calls
    calls_so_far: &mut u32,
    cands.iter().filter_map(|g| data.con_ref(*g)).collect()
    cands: &[GlobalId],
    cands: &[GlobalId],
    clause: &scope::Clause,
    columns: Vec<usize>,
    cx: &Cx,
    data: &TableData<'_>,
    data: &TableData<'_>,
    data: &TableData<'_>,
    data: &TableData<'_>,
    data: &TableData<'_>,
    data: &TableData<'_>,
    el.metas.probe_stack();
    el.metas.probe_stack();
    el: &Elab<'_>,
    el: &Elab<'_>,
    el: &Elab<'_>,
    el: &Elab<'_>,
    el: &Elab<'_>,
    el: &Elab<'_>,
    el: &Elab<'_>,
    explicit: usize,
    for (i, (m, shape)) in members.iter().zip(shapes.drain(..)).enumerate() {
    for clause in clauses {
    if found.iter().any(Option::is_some) || label.tok.is_inserted() {
    if let Tm::Elim {
    k: usize,
    label: ArgLabel,
    label: ArgLabel,
    left: Vec<LeftHandSide>,
    let (mut clauses_so_far, mut calls_so_far) = (0, 0);
    let (mut taken, mut position) = (0, 0);
    let binders = fields.filter_map(|f| f.implicit.as_ref());
    let binders: Vec<Plicity> = (skeleton.iter().enumerate())
    let callees: Vec<Callee<'_>> = (members.iter().zip(&shapes))
    let data = el.seen.directory();
    let each = |parts: &mut Vec<ArgSpelling>| -> Vec<CallArg<Kernel>> {
    let explicit = left.first().map_or(0, |(explicit, _)| explicit.len());
    let explicit_from =
    let fields =
    let found = positions(el, data, cands, label);
    let id = el.binder_id(tok);
    let mut calls = Vec::new();
    let mut left: Vec<LeftHandSide> = Vec::with_capacity(clauses.len());
    let mut locals: crate::hash::Map<ast::BinderId, TokIx> = Default::default();
    let mut marked = |head: &Head, at: Span| el.what_a_call_passes(cx, st, (head, at), &mut met);
    let mut met = Default::default();
    let mut out = Vec::with_capacity(members.len());
    let mut shapes = (members.iter())
    let mut spelled = spelled;
    let mut table = OfAClause {
    let n = (names.iter().position(|t| el.binder_id(*t) == id)).unwrap_or_else(|| {
    let n = names.iter().position(|t| el.binder_id(*t) == id)?;
    let named_until = (left.iter().flat_map(|(_, named)| named))
    let names = table.names[k].clone();
    let text = |t: TokIx| el.text(t).to_string();
    let Written {
    marked: &mut dyn FnMut(&Head, Span) -> Option<std::rc::Rc<StandsFor>>,
    match &mut spelled {
    match antt_text::atoms::as_a_place(&el.terms().name_str(f)) {
    members: &[Written<'_>],
    name: TokIx,
    names: &[TokIx],
    names: &mut Vec<TokIx>,
    names: &mut Vec<TokIx>,
    Ok(match p {
    Ok(out)
    Ok(Shape {
    p: &ast::Pat,
    p: &ast::Pat,
    Pat, PatVar, Plicity,
    pattern_within(el, data, names, p, Span::at(0))
    PatVar(n as u32)
    pub(super) ast: &'t ast::Ast,
    pub(super) at: Span,
    pub(super) calls: Vec<TmRef>,
    pub(super) clauses: &'t [scope::Clause],
    pub(super) columns: Vec<usize>,
    pub(super) first_clause: u32,
    pub(super) name: TokIx,
    pub(super) names: Vec<Vec<TokIx>>,
    pub(super) proofs: &'t [bool],
    pub(super) skeleton: &'t [Option<ImplicitBinder>],
    pub(super) ty: Val,
    pub(super) written: Vec<Vec<Option<TmRef>>>,
    shape_of(el, data, written).map_err(|e| e.came_out_of(written.ast.tree()))
    skeleton: &'t [Option<ImplicitBinder>],
    Some(PatVar(n as u32))
    spelled: ArgSpelling,
    st: &mut Reader<'_, '_>,
    table: &mut OfAClause,
    table: OfAClause,
    Walk { ast }.go(clause.body, &mut |ast, t| {
    while taken < explicit || position < named_until {
    within: Span,
    {
    }
    }
    }
    }
    }
    }
    }
    } = *written;
    } = ast.get(body)
    })
    })
    });
    });
    };
    };
#[allow(clippy::too_many_arguments)]
#[inline(never)]
) -> CallArg<Kernel> {
) -> EResult<Pat<Kernel>> {
) -> EResult<Pat<Kernel>> {
) -> EResult<Vec<(Function<Kernel>, OfAClause)>> {
) -> EResult<Vec<Option<usize>>> {
) -> Vec<Call<Kernel>> {
) -> Vec<Option<usize>> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Scoped clauses as the text that `antt-matches` reads (the matches specification, 4.1, 11.1 and 19.1), and the table that leads back from that
//! text's numbers to the elaborator's own syntax tree.
/// 2.8: whether the WHOLE body is `elim y [ ]`, y a name of the clause.
/// [`positions`], or the refusal of a label that names a field of no candidate but in the other brackets.
/// `within`: the place of the nearest constructor around `p`, for a blank that no text has.
/// A clause's patterns: the explicit ones in order, and those that are written by name.
/// A function as it is written.
/// A refusal here says whose it is.
/// body. (Both sources refuse the rest: the scope checker refuses a name that a written left-hand side binds twice, and the session refuses a binder that a host's left-hand side holds twice.)
/// For each candidate, the position among its fields of the implicit field that `label` names.
/// function that it belongs to. `marked`: what a head in the argument at that place stands for, if it is a `pattern abbrev`.
/// numbers of clauses and of calls run through the whole block.
/// of each `(_ → h)`, which is read as a variable that no text can name (12.4 wants its number), and what a host makes through the builder, where the later hides the earlier in the
/// one binder have one number, so that the crate finds a variable that occurs twice (4.1), and two binders of one spelling are two variables. There are two kinds of those: the `_`
/// The calls of the block's functions in the body of clause `k` of the function whose `table` this is, in the order of the text (11.1). A `where` block does not see the
/// The clause's name that the local with this binder's id is, if it is one.
/// The functions of a `mutual` block as text, in the block's order (11.9); a function on its own is a block of one. A `FunctionId` is the position in the block; the
/// The label of the field called `f`.
/// The labels that a record's pattern or value writes.
/// The number of the variable whose name is token `tok`. A variable is its BINDER, not its spelling (11.1: "only where scope checking refers it to that binder"): two tokens of
/// What a call of a function is read by.
/// What is read off a function's left-hand sides, before any body is looked at.
/// What the numbers in a [`Function`] stand for.
fn argument(
fn calls_of(
fn candidates(data: &TableData<'_>, cands: &[GlobalId]) -> Vec<ConRef> {
fn labels(el: &Elab<'_>, written: &[TokIx]) -> Labels<Kernel> {
fn named_by(el: &Elab<'_>, names: &[TokIx], id: ast::BinderId) -> Option<PatVar> {
fn number(el: &Elab<'_>, names: &mut Vec<TokIx>, tok: TokIx) -> PatVar {
fn pattern_within(
fn positions(
fn positions_of_a_pattern(
fn shape(el: &Elab<'_>, data: &TableData<'_>, written: &Written<'_>) -> EResult<Shape> {
fn shape_of(el: &Elab<'_>, data: &TableData<'_>, written: &Written<'_>) -> EResult<Shape> {
pub(super) fn block(
pub(super) fn body_of(el: &Elab<'_>, ast: &ast::Ast, names: &[TokIx], body: TmRef) -> Body {
pub(super) fn label(el: &Elab<'_>, f: antt_terms::syntax::Name) -> FieldLabel<Kernel> {
pub(super) fn pattern(
pub(super) struct OfAClause {
pub(super) struct Written<'t> {
struct Callee<'t> {
struct Shape {
type LeftHandSide = (Vec<Pat<Kernel>>, Vec<Named<Kernel>>);
use antt_matches::text::{
use antt_terms::syntax::ConRef;
use crate::ast::{self, ArgLabel, ArgPat, GlobalId, Head, ImplicitBinder, PatHead, Tm, TmRef};
use crate::directory::TableData;
use crate::elab::shows::error::{CutShort, EResult, ElabError, ElabErrorKind, Limit, refused};
use crate::elab::shows::kcx::*;
use crate::elab::shows::matches_sem::scan::{self, Walk};
use crate::elab::shows::written_out::StandsFor;
use crate::elab::shows::{Cx, Elab};
use crate::matter::unsupported;
use crate::scope::{self, ClauseLhs};
use crate::span::Span;
use crate::token::TokIx;
use super::Kernel;
use super::scan::{ArgSpelling, MemoPos};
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
};
