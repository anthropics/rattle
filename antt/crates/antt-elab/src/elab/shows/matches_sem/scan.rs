// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Small readers of the scoped text alone. Of clause BODIES, before the compiler of matches builds its tree: the recursive calls,
//! syntactically (matches §11.5, §11). `matches_sem/text.rs` walks a body with [`Walk`], takes each call's arguments with the positions that they are
//! passed at ([`self_call_args`]), and has each SPELLED against the clause's own binders ([`spell_where`], [`ArgSpelling`]): that is the text of a call as
//! `antt-matches` is handed it. Beside them: whether a text holds a hole, the binders of a pattern, and words for messages.

use crate::ast::{
    Arg, ArgLabel, Ast, Binder, GlobalId, Head, ImplicitBinder, LamBinder, Tm, TmRef,
};
use crate::deep::{
    self,
    Piece::{Field, Text, Tree, Trees},
};
use crate::elab::shows::written_out::StandsFor;
use crate::scope::Clause;
use crate::token::TokIx;
use std::fmt;
use std::rc::Rc;

/// A visit: (arena, node).
pub(crate) type Visit<'f> = dyn FnMut(&Ast, TmRef) + 'f;

/// The walk over a clause body: `f` at every node under `t` that can hold a call (types of
/// binders included; cofibrations and patterns not). It keeps no count of the binders it passes:
/// a use of a local is its binder's id, which means the same at any depth.
pub(crate) struct Walk<'e> {
    pub ast: &'e Ast,
}

impl Walk<'_> {
    /// Calls `f` on `t` and on what is under it, except an application's function that is no section: each node before
    /// what is under it, in the order written. A loop over a list of what is still to visit, so
    /// that neither the depth nor the length of a term costs stack.
    pub(crate) fn go(&self, t: TmRef, f: &mut Visit<'_>) {
        let ast = self.ast;
        // (`under_only`: `f` is not to be called on the node, only on what is under it. It is the
        // head of a spine: as an application's function it is not visited, and as the term a
        // projection stands on it was visited with the projection)
        let mut todo: Vec<(TmRef, bool)> = vec![(t, false)];
        let mut under: Vec<TmRef> = Vec::new();
        while let Some((t, under_only)) = todo.pop() {
            if !under_only {
                f(ast, t);
            }
            match ast.get(t) {
                Tm::App(..) | Tm::Proj(..) | Tm::ProjN(..) | Tm::InS(_) | Tm::OutS(_) => {
                    // (a flat sequence of arguments and projections, `(h x₁).f x₂ …`: an application's function
                    // position is a prefix of its spine and is not visited; the term a projection stands on is.
                    // What is under the head `h` comes next, then the arguments in the order written)
                    let (mut h, mut applied) = (t, false);
                    loop {
                        match ast.get(h) {
                            Tm::App(g, arg) => {
                                match arg {
                                    Arg::Explicit(x) | Arg::Named(_, x) => todo.push((*x, false)),
                                    Arg::Levels(_) => {}
                                }
                                (h, applied) = (*g, true);
                            }
                            Tm::Proj(a, _) | Tm::ProjN(a, ..) | Tm::InS(a) | Tm::OutS(a) => {
                                (h, applied) = (*a, false);
                                f(ast, h);
                            }
                            _ => break,
                        }
                    }
                    // (a section is a term of its own, a λ, so it is visited)
                    todo.push((h, !(applied && ast.is_a_section(h))));
                }
                Tm::OpApp { args, .. } => under.extend(args.iter().flatten()),
                Tm::Ext(_, a, faces) | Tm::Sub(a, faces) => {
                    under.push(*a);
                    under.extend(faces.iter().map(|fc| fc.body));
                }
                Tm::Head(Head::Hole {
                    contents: Some(c), ..
                }) => under.push(*c),
                Tm::Head(_)
                | Tm::Type(_)
                | Tm::I
                | Tm::F
                | Tm::Prf(_)
                | Tm::Dim(_)
                | Tm::Numeral(_)
                | Tm::Text(_)
                | Tm::Cof(_)
                | Tm::Refused(_) => {}
                Tm::PatVar(_)
                | Tm::PatAnon(_)
                | Tm::PatHyp(..)
                | Tm::PatTuple(_)
                | Tm::PatNest(_) => {}
                Tm::Lam(bs, body) => {
                    // (a repeated binder shares its type node with the one before it)
                    under.extend(bs.iter().filter_map(LamBinder::written_type));
                    under.push(*body);
                }
                Tm::Pi(bs, cod) => {
                    under.extend(types_of(bs));
                    under.push(*cod);
                }
                Tm::Times(bs) | Tm::RecTy(bs, _) => under.extend(types_of(bs)),
                Tm::Sys(faces) => under.extend(faces.iter().map(|fc| fc.body)),
                Tm::RecordLit(fs) => under.extend(fs.iter().map(|(_, x)| *x)),
                Tm::RecordUpdate(of, fs) => {
                    under.push(*of);
                    under.extend(fs.iter().map(|(_, x)| *x));
                }
                Tm::Let { ty, val, body, .. } => {
                    under.extend(*ty);
                    under.extend([*val, *body]);
                }
                Tm::Unfold(_, body) => under.push(*body),
                Tm::Coe {
                    r, s, line, body, ..
                } => under.extend([*r, *s, *line, *body]),
                Tm::Hcom { r, s, cap, tubes } => {
                    under.extend([*r, *s, *cap]);
                    under.extend(tubes.iter().map(|tb| tb.body));
                }
                Tm::Com {
                    r,
                    s,
                    line,
                    cap,
                    tubes,
                    ..
                } => {
                    under.extend([*r, *s, *line, *cap]);
                    under.extend(tubes.iter().map(|tb| tb.body));
                }
                Tm::Tuple(xs) | Tm::Tactic { args: xs, .. } => under.extend(xs),
                Tm::Back(x) => under.push(*x),
                Tm::Brought { by, members } => {
                    under.push(*by);
                    under.extend(members);
                }
                Tm::V(xs) => under.extend(xs),
                Tm::Vin(xs) | Tm::Vproj(xs) => under.extend(xs),
                Tm::Elim {
                    scrut,
                    motives,
                    cases,
                } => {
                    under.extend(*scrut);
                    under.extend(motives);
                    under.extend(cases.iter().map(|c| c.body));
                }
            }
            // (in reverse, so that they come off the list in source order)
            todo.extend(under.drain(..).rev().map(|x| (x, false)));
        }
    }
}

/// A Π/Σ telescope's types: each non-repeated one (a repeated binder shares the node of the one
/// before it).
fn types_of(bs: &[Binder]) -> impl Iterator<Item = TmRef> + '_ {
    bs.iter().filter(|b| !b.repeats).map(|b| b.ty)
}

/// A self-application at node `t` (its head the function's own declaring token `self_tok`): its
/// arguments with the positions they are passed at — an operator's operands first, then the
/// ordinary arguments after them; implicit ones by the name `{x = e}` writes ([`MemoPos::implicits`]; `skeleton`: the function's).
/// `None` for any other node. A section of the function is a call that leaves its open places out.
pub(crate) fn self_call_args(
    ast: &Ast,
    text: &dyn Fn(TokIx) -> String,
    t: TmRef,
    self_tok: TokIx,
    skeleton: &[Option<ImplicitBinder>],
) -> Option<Vec<(MemoPos, TmRef)>> {
    let mut explicit = Vec::new();
    // (each with the number of explicit arguments applied after it)
    let mut named = Vec::new();
    let mut h = t;
    loop {
        match ast.get(h) {
            Tm::App(g, Arg::Explicit(a)) => {
                explicit.push(*a);
                h = *g;
            }
            Tm::App(g, Arg::Named(n, a)) => {
                named.push((explicit.len(), *n, *a));
                h = *g;
            }
            Tm::App(g, Arg::Levels(_)) => h = *g,
            _ => break,
        }
    }
    explicit.reverse();
    let holes: Vec<Option<TmRef>> = match ast.get(h) {
        Tm::Head(Head::Sibling(tok)) if *tok == self_tok => Vec::new(),
        Tm::OpApp {
            op: Head::Sibling(tok),
            args,
            ..
        } if *tok == self_tok && (h == t || !ast.is_a_section(h)) => args.clone(),
        _ => return None,
    };
    let mut out: Vec<(MemoPos, TmRef)> = Vec::new();
    for (i, a) in holes.iter().enumerate() {
        if let Some(a) = a {
            out.push((MemoPos::Explicit(i), *a));
        }
    }
    for (i, a) in explicit.iter().enumerate() {
        out.push((MemoPos::Explicit(holes.len() + i), *a));
    }
    let all = holes.len() + explicit.len();
    named.reverse();
    let written: Vec<(usize, ArgLabel, String)> = (named.iter())
        .map(|(after, label, _)| (all - after, *label, text(label.tok)))
        .collect();
    let places = MemoPos::implicits(skeleton, &written);
    out.extend(places.into_iter().zip(named.into_iter().map(|(_, _, a)| a)));
    Some(out)
}

/// How the argument `t` of a call is spelled ([`ArgSpelling`]); `marked`: what a head stands for, if it is a `pattern abbrev`. A hole is spelled as a `_` is, wherever it stands in the argument (the matches specification, 16.6 (c)).
pub(crate) fn spell_where(
    ast: &Ast,
    t: TmRef,
    binder: &dyn Fn(crate::ast::BinderId) -> Option<TokIx>,
    marked: &mut dyn FnMut(&Head) -> Option<Rc<StandsFor>>,
) -> ArgSpelling {
    /// What the parts are parts of.
    enum Of {
        /// a marked definition, whose arguments they are
        Marked(Rc<StandsFor>),
        /// a constructor's candidates, how many of the parts are its explicit arguments, and the
        /// labels of the others
        Con(Vec<crate::ast::GlobalId>, usize, Vec<ArgLabel>),
        /// a tuple, or a record's value with its labels
        Tuple(Option<Vec<TokIx>>),
    }
    /// What is being spelled.
    struct Open {
        of: Of,
        parts: std::vec::IntoIter<TmRef>,
        spelled: Vec<ArgSpelling>,
    }
    // `t`'s spelling, or `t` opened if it has parts to spell first
    let mut read = |t: TmRef| -> Result<ArgSpelling, Open> {
        let open = |of, parts: Vec<TmRef>| Open {
            of,
            spelled: Vec::with_capacity(parts.len()),
            parts: parts.into_iter(),
        };
        Ok(match ast.get(t) {
            Tm::Head(Head::Placeholder | Head::Hole { .. }) => ArgSpelling::Blank,
            Tm::Head(Head::Local(ix)) => match binder(*ix) {
                Some(tok) => ArgSpelling::Binder(tok, 0),
                None => ArgSpelling::Other,
            },
            Tm::Tuple(ts) => return Err(open(Of::Tuple(None), ts.clone())),
            Tm::RecordLit(fields) => {
                let (labels, parts) = fields.iter().copied().unzip();
                return Err(open(Of::Tuple(Some(labels)), parts));
            }
            Tm::App(..) | Tm::OpApp { .. } | Tm::Head(_) => {
                let mut explicit: Vec<TmRef> = Vec::new();
                let mut named: Vec<(ArgLabel, TmRef)> = Vec::new();
                let mut cur = t;
                let head = loop {
                    match ast.get(cur) {
                        Tm::App(f, Arg::Explicit(a)) => {
                            explicit.push(*a);
                            cur = *f;
                        }
                        Tm::App(f, Arg::Named(n, a)) => {
                            named.push((*n, *a));
                            cur = *f;
                        }
                        Tm::App(_, Arg::Levels(_)) => return Ok(ArgSpelling::Other),
                        Tm::OpApp { op, args, .. } => {
                            if args.iter().any(|a| a.is_none()) {
                                return Ok(ArgSpelling::Other);
                            }
                            explicit.extend(args.iter().rev().flatten());
                            break op;
                        }
                        Tm::Head(h) => break h,
                        _ => return Ok(ArgSpelling::Other),
                    }
                };
                explicit.reverse();
                // (before the arguments that a pattern gives stand the parameters of its blocks, where they are written)
                if let Some(it) = marked(head)
                    && let Some(before) = explicit.len().checked_sub(it.takes())
                {
                    return Err(open(Of::Marked(it), explicit.split_off(before)));
                }
                match head {
                    Head::Local(ix) if named.is_empty() => match binder(*ix) {
                        Some(tok) => ArgSpelling::Binder(tok, explicit.len() as u32),
                        None => ArgSpelling::Other,
                    },
                    Head::Con(cands) => {
                        let (names, named): (Vec<_>, Vec<_>) = named.into_iter().unzip();
                        let con = Of::Con(cands.clone(), explicit.len(), names);
                        explicit.extend(named);
                        return Err(open(con, explicit));
                    }
                    _ => ArgSpelling::Other,
                }
            }
            _ => ArgSpelling::Other,
        })
    };
    let mut above: Vec<Open> = Vec::new();
    let mut next = t;
    loop {
        let mut done = match read(next) {
            Ok(spelled) => Some(spelled),
            Err(open) => {
                above.push(open);
                None
            }
        };
        // up to the nearest one with a part still to spell
        next = loop {
