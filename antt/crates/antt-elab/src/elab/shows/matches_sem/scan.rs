























                                    Arg::Explicit(x) | Arg::Named(_, x) => todo.push((*x, false)),
                                    Arg::Levels(_) => {}
                                (h, applied) = (*a, false);
                                (h, applied) = (*g, true);
                                f(ast, h);
                                match arg {
                                return Ok(ArgSpelling::Other);
                                }
                            _ => break,
                            break op;
                            cur = *f;
                            cur = *f;
                            explicit.extend(args.iter().rev().flatten());
                            explicit.push(*a);
                            if args.iter().any(|a| a.is_none()) {
                            named.push((*n, *a));
                            Tm::App(g, arg) => {
                            Tm::Proj(a, _) | Tm::ProjN(a, ..) | Tm::InS(a) | Tm::OutS(a) => {
                            }
                            }
                            }
                        _ => return Ok(ArgSpelling::Other),
                        cands,
                        explicit.extend(named);
                        explicit: spelled,
                        let (names, named): (Vec<_>, Vec<_>) = named.into_iter().unzip();
                        let con = Of::Con(cands.clone(), explicit.len(), names);
                        match ast.get(h) {
                        named: names.into_iter().zip(named).collect(),
                        None => ArgSpelling::Other,
                        return Err(open(con, explicit));
                        Some(tok) => ArgSpelling::Binder(tok, explicit.len() as u32),
                        Tm::App(_, Arg::Levels(_)) => return Ok(ArgSpelling::Other),
                        Tm::App(f, Arg::Explicit(a)) => {
                        Tm::App(f, Arg::Named(n, a)) => {
                        Tm::Head(h) => break h,
                        Tm::OpApp { op, args, .. } => {
                        }
                        }
                        }
                        }
                    && let Some(before) = explicit.len().checked_sub(it.takes())
                    && named.iter().zip(named2).all(|((x, _), (y, _))| x == y)
                    ("cands", Field(cands)),
                    ("explicit", explicit),
                    ("named", named),
                    ..
                    // (a flat sequence of arguments and projections, `(h x₁).f x₂ …`: an application's function
                    // (a repeated binder shares its type node with the one before it)
                    // (a section is a term of its own, a λ, so it is visited)
                    // position is a prefix of its spine and is not visited; the term a projection stands on is.
                    // What is under the head `h` comes next, then the arguments in the order written)
                    _ => ArgSpelling::Other,
                    ArgPat::Explicit(p) | ArgPat::Named(_, p) => p,
                    ArgSpelling::Con {
                    cands,
                    cands: cands2,
                    cap,
                    cases,
                    contents: Some(c), ..
                    explicit,
                    explicit, named, ..
                    explicit, named, ..
                    explicit: explicit2,
                    Head::Con(cands) => {
                    Head::Local(ix) if named.is_empty() => match binder(*ix) {
                    let (mut h, mut applied) = (t, false);
                    let named = spelled.split_off(explicit);
                    line,
                    loop {
                    match ast.get(cur) {
                    motives,
                    named,
                    named: named2,
                    r,
                    r, s, line, body, ..
                    return Err(open(Of::Marked(it), explicit.split_off(before)));
                    s,
                    scrut,
                    todo.extend(explicit.drain(..).filter(nests));
                    todo.extend(named.drain(..).map(|(_, a)| a).filter(nests));
                    todo.extend(parts.drain(..).filter(nests))
                    todo.push((&g.ast, *ty, clauses))
                    todo.push((h, !(applied && ast.is_a_section(h))));
                    tubes,
                    under.extend(*scrut);
                    under.extend(*ty);
                    under.extend([*r, *s, *cap]);
                    under.extend([*r, *s, *line, *cap]);
                    under.extend([*val, *body]);
                    under.extend(bs.iter().filter_map(LamBinder::written_type));
                    under.extend(cases.iter().map(|c| c.body));
                    under.extend(faces.iter().map(|fc| fc.body));
                    under.extend(fs.iter().map(|(_, x)| *x));
                    under.extend(members);
                    under.extend(motives);
                    under.extend(tubes.iter().map(|tb| tb.body));
                    under.extend(tubes.iter().map(|tb| tb.body));
                    under.extend(types_of(bs));
                    under.push(*a);
                    under.push(*body);
                    under.push(*by);
                    under.push(*cod);
                    under.push(*of);
                    }
                    }
                    }
                    }
                    },
                (cands, explicit.len(), named.len()) == (cands2, explicit2.len(), named2.len())
                (ps.len(), ls) == (qs.len(), ms)
                .find(|k| skeleton[*k].as_ref().is_some_and(|y| y.takes(*label, x)));
                .take_while(|k| skeleton[*k].is_some())
                // (a name and projections)
                // (before the arguments that a pattern gives stand the parameters of its blocks, where they are written)
                ];
                _ => return true,
                above.push(open);
                ArgSpelling::Blank | ArgSpelling::Binder(..) | ArgSpelling::Other => false,
                ArgSpelling::Blank | ArgSpelling::Binder(..) | ArgSpelling::Other => {}
                ArgSpelling::Con {
                ArgSpelling::Con {
                ArgSpelling::Tuple(parts, _) | ArgSpelling::Marked(_, parts) => !parts.is_empty(),
                ArgSpelling::Tuple(parts, _) | ArgSpelling::Marked(_, parts) => {
                break part;
                cands,
                Con {
                Con {
                crate::scope::ScopedKind::Function { ty, clauses, .. } => {
                crate::scope::ScopedKind::Open { .. } => {}
                deep::record(out, "Con", fields);
                deep::tuple(out, "Binder", [Field(t), Field(n)])
                deep::tuple(out, "Marked", [Field(it), args]);
                deep::tuple(out, "Tuple", [parts, Field(labels)]);
                explicit,
                explicit.push(*a);
                explicit.reverse();
                f(ast, t);
                h = *g;
                h = *g;
                if let Some(it) = marked(head)
                let (labels, parts) = fields.iter().copied().unzip();
                let args = Trees(args.iter().map(Part::Arg).collect());
                let explicit = Trees(explicit.iter().map(Part::Arg).collect());
                let fields = [
                let head = loop {
                let mut cur = t;
                let mut explicit: Vec<TmRef> = Vec::new();
                let mut named: Vec<(ArgLabel, TmRef)> = Vec::new();
                let mut ps = pats.iter().map(|a| match a {
                let mut ps = ps.iter();
                let named = Trees(named.iter().map(Part::Named).collect());
                let parts = Trees(parts.iter().map(Part::Arg).collect());
                match head {
                named,
                named.push((explicit.len(), *n, *a));
                None
                None => ArgSpelling::Other,
                None => MemoPos::Named(x.clone()),
                of, mut spelled, ..
                Of::Con(cands, explicit, names) => {
                Of::Marked(it) => ArgSpelling::Marked(it, spelled),
                Of::Tuple(labels) => ArgSpelling::Tuple(spelled, labels),
                Rc::ptr_eq(it, other)
                return done.expect("nothing is open, so the whole is spelled");
                return Err(open(Of::Tuple(Some(labels)), parts));
                self.later.extend(ps.rev());
                self.later.extend(ps.rev());
                self.next = ps.next();
                self.next = ps.next();
                Some(k) => MemoPos::Shared(k),
                Some(tok) => ArgSpelling::Binder(tok, 0),
                Tm::App(..) | Tm::Proj(..) | Tm::ProjN(..) | Tm::InS(_) | Tm::OutS(_) => {
                Tm::Back(x) => under.push(*x),
                Tm::Brought { by, members } => {
                Tm::Coe {
                Tm::Com {
                Tm::Elim {
                Tm::Ext(_, a, faces) | Tm::Sub(a, faces) => {
                Tm::Hcom { r, s, cap, tubes } => {
                Tm::Head(_)
                Tm::Head(Head::Hole {
                Tm::Lam(bs, body) => {
                Tm::Let { ty, val, body, .. } => {
                Tm::OpApp { args, .. } => under.extend(args.iter().flatten()),
                Tm::PatVar(_)
                Tm::Pi(bs, cod) => {
                Tm::RecordLit(fs) => under.extend(fs.iter().map(|(_, x)| *x)),
                Tm::RecordUpdate(of, fs) => {
                Tm::Sys(faces) => under.extend(faces.iter().map(|fc| fc.body)),
                Tm::Times(bs) | Tm::RecTy(bs, _) => under.extend(types_of(bs)),
                Tm::Tuple(xs) | Tm::Tactic { args: xs, .. } => under.extend(xs),
                Tm::Unfold(_, body) => under.push(*body),
                Tm::V(xs) => under.extend(xs),
                Tm::Vin(xs) | Tm::Vproj(xs) => under.extend(xs),
                todo.extend(explicit.iter().zip(explicit2));
                todo.extend(named.iter().zip(named2).map(|((_, a), (_, b))| (a, b)));
                todo.extend(ps.iter().zip(qs));
                todo.extend(ps.iter().zip(qs));
                {
                | Tm::Cof(_)
                | Tm::Dim(_)
                | Tm::F
                | Tm::I
                | Tm::Numeral(_)
                | Tm::PatAnon(_)
                | Tm::PatHyp(..)
                | Tm::PatNest(_) => {}
                | Tm::PatTuple(_)
                | Tm::Prf(_)
                | Tm::Refused(_) => {}
                | Tm::Text(_)
                | Tm::Type(_)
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
                } => !explicit.is_empty() || !named.is_empty(),
                } => under.extend([*r, *s, *line, *body]),
                } => {
                } => {
                } => {
                }) => under.push(*c),
                });
                },
                },
                };
            (
            (Binder(t, n), Binder(u, m)) => (t, n) == (u, m),
            (Blank | Binder(..) | Con { .. } | Tuple(..) | Marked(..) | Other, _) => false,
            (Blank, Blank) | (Other, Other) => true,
            (Marked(it, ps), Marked(other, qs)) => {
            (Tuple(ps, ls), Tuple(qs, ms)) => {
            ) => {
            ..
            .collect();
            .filter(|k| skeleton[*k].is_none())
            // (a name that is not expected there is refused where the call or the pattern is elaborated)
            // (in reverse, so that they come off the list in source order)
            0 => Some(0),
            _ => ArgSpelling::Other,
            _ => break,
            _ => explicit.get(before - 1).map(|k| k + 1),
            Arg(&'a ArgSpelling),
            args,
            cursor = found.map_or(cursor, |k| k + 1);
            cursor = run(*before).map_or(cursor, |from| cursor.max(from));
            done = Some(match of {
            Err(open) => {
            if !under_only {
            if let Some(part) = top.parts.next() {
            let found = (cursor..skeleton.len())
            let nests = |a: &ArgSpelling| match a {
            let Open {
            let Some(top) = above.last_mut() else {
            match &g.kind {
            match a {
            match ast.get(t) {
            Named(&'a (ArgLabel, ArgSpelling)),
            of,
            Ok(spelled) => Some(spelled),
            op: Head::Sibling(tok),
            out.push((MemoPos::Explicit(i), *a));
            out.push(match found.filter(|_| shared(x)) {
            Part::Arg(ArgSpelling::Binder(t, n)) => {
            Part::Arg(ArgSpelling::Blank) => out.push(Text("Blank")),
            Part::Arg(ArgSpelling::Con {
            Part::Arg(ArgSpelling::Marked(it, args)) => {
            Part::Arg(ArgSpelling::Other) => out.push(Text("Other")),
            Part::Arg(ArgSpelling::Tuple(parts, labels)) => {
            Part::Named((x, a)) => deep::tuple(out, "", [Field(x), Tree(Part::Arg(a))]),
            parts: parts.into_iter(),
            Pat::Con { pats, .. } => {
            Pat::Hyp(y, h) => out.extend([*y, *h]),
            Pat::Tuple(_) | Pat::Record(..) | Pat::Con { .. } => {}
            Pat::Tuple(ps) | Pat::Record(.., ps) => {
            Pat::Var(_) | Pat::Anon(_) | Pat::Hyp(..) => {}
            Pat::Var(t) | Pat::Anon(t) => out.push(*t),
            return true;
            return true;
            spelled: Vec::with_capacity(parts.len()),
            take(&mut a, &mut todo);
            Tm::App(..) | Tm::OpApp { .. } | Tm::Head(_) => {
            Tm::App(g, Arg::Explicit(a)) => {
            Tm::App(g, Arg::Levels(_)) => h = *g,
            Tm::App(g, Arg::Named(n, a)) => {
            Tm::Head(Head::Local(ix)) => match binder(*ix) {
            Tm::Head(Head::Placeholder | Head::Hole { .. }) => ArgSpelling::Blank,
            Tm::RecordLit(fields) => {
            Tm::Tuple(ts) => return Err(open(Of::Tuple(None), ts.clone())),
            todo.extend(under.drain(..).rev().map(|x| (x, false)));
            top.spelled.extend(done.take());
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
            } = above.pop().expect("seen just above");
            }) => {
            });
            });
            },
            };
            };
        .collect();
        .map(|(after, label, _)| (all - after, *label, text(label.tok)))
        // (`under_only`: `f` is not to be called on the node, only on what is under it. It is the
        // (only what nests goes on the list, so `suc n` and `suc zero` allocate nothing)
        // head of a spine: as an application's function it is not visited, and as the term a
        // projection stands on it was visited with the projection)
        // up to the nearest one with a part still to spell
        // where the explicit arguments stand, so that the run of implicit ones after `before` of them begins at `run(before)`
        /// a constructor's candidates, how many of the parts are its explicit arguments, and the
        /// a marked definition, whose arguments they are
        /// a tuple, or a record's value with its labels
        /// labels of the others
        _ => return None,
        ast.children(r, &mut kids);
        before.iter().filter(names_x).count() == 1 + takers.count()
        cands: Vec<GlobalId>,
        Con(Vec<crate::ast::GlobalId>, usize, Vec<ArgLabel>),
        deep::equal((self, other), |pair, todo| match pair {
        deep::write(f, Part::Arg(self), |part, out| match part {
        enum Part<'a> {
        explicit: Vec<ArgSpelling>,
        fn take(a: &mut ArgSpelling, todo: &mut Vec<ArgSpelling>) {
        for (before, label, x) in written {
        for g in clauses.iter().flat_map(|c| &c.where_) {
        if in_term(ast, ty) || clauses.iter().any(|c| in_term(ast, c.body)) {
        if let Some(a) = a {
        if wanted(ast.get(r)) {
        later: Vec::new(),
        let (mut cursor, mut out) = (0, Vec::with_capacity(written.len()));
        let ast = self.ast;
        let explicit: Vec<usize> = (0..skeleton.len())
        let mut done = match read(next) {
        let mut todo = Vec::new();
        let mut todo: Vec<(TmRef, bool)> = vec![(t, false)];
        let mut under: Vec<TmRef> = Vec::new();
        let names_x = |a: &&ArgPat| matches!(a, ArgPat::Named(y, _) if el.fits(*y, b));
        let open = |of, parts: Vec<TmRef>| Open {
        let p = self.next.take().or_else(|| self.later.pop())?;
        let run = |before: usize| match before {
        let shared = |x: &String| skeleton.iter().flatten().filter(|y| y.name == *x).count() > 1;
        Marked(Rc<StandsFor>),
        match ast.get(h) {
        match p {
        match p {
        named: Vec<(ArgLabel, ArgSpelling)>,
        next = loop {
        next: Some(p),
        of: Of,
        Ok(match ast.get(t) {
        out
        out.push((MemoPos::Explicit(holes.len() + i), *a));
        parts: std::vec::IntoIter<TmRef>,
        skeleton: &[Option<ImplicitBinder>],
        Some(p)
        spelled: Vec<ArgSpelling>,
        take(self, &mut todo);
        Tm::Head(Head::Sibling(tok)) if *tok == self_tok => Vec::new(),
        Tm::OpApp {
        Tuple(Option<Vec<TokIx>>),
        use ArgSpelling::{Binder, Blank, Con, Marked, Other, Tuple};
        use crate::ast::{ArgPat, Pat};
        while let Some((t, under_only)) = todo.pop() {
        while let Some(mut a) = todo.pop() {
        work.append(&mut kids);
        written: &[(usize, ArgLabel, String)],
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
        } if *tok == self_tok && (h == t || !ast.is_a_section(h)) => args.clone(),
        })
        })
        })
        };
        };
        };
        };
    ) -> Vec<MemoPos> {
    // (each with the number of explicit arguments applied after it)
    // `t`'s spelling, or `t` opened if it has parts to spell first
    /// (the root, then the first child of the pattern yielded last: kept out of `later`, so nested
    /// `_`, or an implicit field or argument left unwritten: a metavariable when the call is
    /// `written` has the number of explicit arguments written before each one, its label and its name, in the order of the text. `{x = …}` means
    /// a `pattern abbrev`, at the arguments that a pattern gives
    /// a constructor applied, as written: the overloaded name's candidates, its explicit arguments
    /// a tuple literal, flat as written; or a record's value, with its labels
    /// An implicit argument whose name another implicit argument of the function has too: by its place in the function's skeleton.
    /// anything at the pattern's variables there)
    /// anything else — a body-bound local, another function applied, a projection, …: no rule
    /// Calls `f` on `t` and on what is under it, except an application's function that is no section: each node before
    /// elaborated — solved to what stands there unless something else the call writes pins it
    /// first
    /// in order (an operator's holes first; a path constructor's dimensions last) and its implicit
    /// infinitary field's variable stands applied where its hypothesis is meant)
    /// one of the clause's own pattern binders, or one that a case of an `elim` on such a binder binds, by token, applied to this many arguments (an
    /// one-argument patterns allocate nothing)
    /// ones by field name
    /// reads its SPELLING (its value may still be read off where it stands, which may put
    /// that neither the depth nor the length of a term costs stack.
    /// The implicit arguments that are written by name, in a pattern or in a call, of the function whose implicit skeleton is `skeleton`:
    /// the next implicit argument named `x`, and none beyond the next explicit one (spec §4.11).
    /// What is being spelled.
    /// what is under it, in the order written. A loop over a list of what is still to visit, so
    /// What the parts are parts of.
    Arg, ArgLabel, Ast, Binder, GlobalId, Head, ImplicitBinder, LamBinder, Tm, TmRef,
    ast: &Ast,
    ast: &Ast,
    before: &[crate::ast::ArgPat],
    Binder(TokIx, u32),
    binder: &dyn Fn(crate::ast::BinderId) -> Option<TokIx>,
    Blank,
    bs.iter().filter(|b| !b.repeats).map(|b| b.ty)
    Con {
    el: &crate::elab::shows::Elab<'_>,
    enum Of {
    Explicit(usize),
    explicit.reverse();
    false
    false
    fn drop(&mut self) {
    fn eq(&self, other: &ArgSpelling) -> bool {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    fn next(&mut self) -> Option<&'a crate::ast::Pat> {
    for (i, a) in explicit.iter().enumerate() {
    for (i, a) in holes.iter().enumerate() {
    for p in pat_walk(p) {
    holds(ast, ty, clauses, |t| matches!(t, Tm::Elim { .. }))
    later: Vec<&'a crate::ast::Pat>,
    let (mut work, mut kids) = (vec![t], Vec::new());
    let all = holes.len() + explicit.len();
    let holes: Vec<Option<TmRef>> = match ast.get(h) {
    let in_term = |ast: &Ast, t: TmRef| term_holds(ast, t, &wanted);
    let mut above: Vec<Open> = Vec::new();
    let mut explicit = Vec::new();
    let mut h = t;
    let mut named = Vec::new();
    let mut next = t;
    let mut out: Vec<(MemoPos, TmRef)> = Vec::new();
    let mut read = |t: TmRef| -> Result<ArgSpelling, Open> {
    let mut takers = passed.iter().flatten().filter(|b| el.fits(x, b));
    let mut todo = vec![(ast, ty, clauses)];
    let places = MemoPos::implicits(skeleton, &written);
    let written: Vec<(usize, ArgLabel, String)> = (named.iter())
    loop {
    loop {
    Marked(Rc<StandsFor>, Vec<ArgSpelling>),
    marked: &mut dyn FnMut(&Head) -> Option<Rc<StandsFor>>,
    Named(String),
    named.reverse();
    next: Option<&'a crate::ast::Pat>,
    Other,
    out.extend(places.into_iter().zip(named.into_iter().map(|(_, _, a)| a)));
    passed: &[Option<ImplicitBinder>],
    PatWalk {
    Piece::{Field, Text, Tree, Trees},
    pub ast: &'e Ast,
    pub(crate) fn go(&self, t: TmRef, f: &mut Visit<'_>) {
    pub(crate) fn implicits(
    self,
    self_tok: TokIx,
    Shared(usize),
    skeleton: &[Option<ImplicitBinder>],
    Some(out)
    struct Open {
    t: TmRef,
    t: TmRef,
    takers.next().is_some_and(|b| {
    text: &dyn Fn(TokIx) -> String,
    Tuple(Vec<ArgSpelling>, Option<Vec<TokIx>>),
    type Item = &'a crate::ast::Pat;
    use crate::ast::ArgPat;
    use crate::ast::Pat;
    while let Some((ast, ty, clauses)) = todo.pop() {
    while let Some(r) = work.pop() {
    x: ArgLabel,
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
    })
    },
    };
    };
#[derive(Clone, PartialEq, Eq, Debug)]
) -> ArgSpelling {
) -> bool {
) -> Option<Vec<(MemoPos, TmRef)>> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `antt-matches` is handed it. Beside them: whether a text holds a hole, the binders of a pattern, and words for messages.
//! passed at ([`self_call_args`]), and has each SPELLED against the clause's own binders ([`spell_where`], [`ArgSpelling`]): that is the text of a call as
//! Small readers of the scoped text alone. Of clause BODIES, before the compiler of matches builds its tree: the recursive calls,
//! syntactically (matches §11.5, §11). `matches_sem/text.rs` walks a body with [`Walk`], takes each call's arguments with the positions that they are
///
/// (pre-order, in source order). A loop over a work list, so stack use does not grow with the
/// [`pat_walk`]'s iterator.
/// `None` for any other node. A section of the function is a call that leaves its open places out.
/// A `where` item that is neither a function nor an `open` line counts as holding one.
/// A call argument as much as the syntactic rules read of it, spelled against the CLAUSE's binders rather than the tree's
/// A self-application at node `t` (its head the function's own declaring token `self_tok`): its
/// a use of a local is its binder's id, which means the same at any depth.
/// A visit: (arena, node).
/// A Π/Σ telescope's types: each non-repeated one (a repeated binder shares the node of the one
/// arguments with the positions they are passed at — an operator's operands first, then the
/// before it).
/// binders included; cofibrations and patterns not). It keeps no count of the binders it passes:
/// Compared by a loop, as it is freed by one: the derived `==` recurses.
/// Every binder token of a pattern, in source order: the order in which the scope checker brings them into scope.
/// Every pattern in `p`: itself, then what it holds, each before what stands to its right
/// Freed by a loop: the drop glue that rustc writes recurses, a stack frame or more for each level of
/// How the argument `t` of a call is spelled ([`ArgSpelling`]); `marked`: what a head stands for, if it is a `pattern abbrev`. A hole is spelled as a `_` is, wherever it stands in the argument (the matches specification, 16.6 (c)).
/// index among the explicit ones, or an implicit argument by the name `{x = …}` writes.
/// It has no `Clone`. The one that the compiler derives recurses, and nothing copies a spelling.
/// nesting depth.
/// nesting.
/// ordinary arguments after them; implicit ones by the name `{x = e}` writes ([`MemoPos::implicits`]; `skeleton`: the function's).
/// patterns name `x` once for each.
/// Printed by a loop, for the same reason ([`deep`]).
/// The position at which a call passes an argument ([`self_call_args`]): an explicit argument by its
/// The walk over a clause body: `f` at every node under `t` that can hold a call (types of
/// variables, which do not exist yet when it is taken.
/// Whether a `{x = p}` that found no implicit `{x}` to take repeats an earlier pattern: the positions `passed`, which the patterns `before` it reach, have implicits `{x}`, and those
/// Whether a term that is `wanted` stands in `t`, itself included. (By a loop: a term is as deep as the text makes it.)
/// Whether a term that is `wanted` stands in the signature `ty`, in the body of one of `clauses`, or anywhere in their `where` blocks.
/// Whether an `elim` stands there. Unless it is flat, the clause that holds it is read again (13.11).
fn holds(ast: &Ast, ty: TmRef, clauses: &[Clause], wanted: impl Fn(&Tm) -> bool) -> bool {
fn term_holds(ast: &Ast, t: TmRef, wanted: &dyn Fn(&Tm) -> bool) -> bool {
fn types_of(bs: &[Binder]) -> impl Iterator<Item = TmRef> + '_ {
impl Drop for ArgSpelling {
impl Eq for ArgSpelling {}
impl fmt::Debug for ArgSpelling {
impl MemoPos {
impl PartialEq for ArgSpelling {
impl Walk<'_> {
impl<'a> Iterator for PatWalk<'a> {
pub enum ArgSpelling {
pub enum MemoPos {
pub(crate) fn binders_of(p: &crate::ast::Pat, out: &mut Vec<TokIx>) {
pub(crate) fn holds_an_elim(ast: &Ast, ty: TmRef, clauses: &[Clause]) -> bool {
pub(crate) fn names_again(
pub(crate) fn pat_walk(p: &crate::ast::Pat) -> PatWalk<'_> {
pub(crate) fn self_call_args(
pub(crate) fn spell_where(
pub(crate) struct PatWalk<'a> {
pub(crate) struct Walk<'e> {
pub(crate) type Visit<'f> = dyn FnMut(&Ast, TmRef) + 'f;
use crate::ast::{
use crate::deep::{
use crate::elab::shows::written_out::StandsFor;
use crate::scope::Clause;
use crate::token::TokIx;
use std::fmt;
use std::rc::Rc;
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
};
