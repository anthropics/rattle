// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The surface builder (src/build.rs) held against antt's own scope checker: every group the scope
//! checker makes of a text is built again through the builder's public formers and must come out
//! the same tree, and a module checked with the rebuilt groups must be reported as it is with the
//! scope checker's own. Whatever the builder cannot express shows here at once.

use super::clauses_depth::braces;
use super::nm;
use crate::ast::{self, Ast, Coercion, Tm, TmRef};
use crate::build::{
    self, ArgPat, Argument, Bind, Builder, Case, Coe, Com, Face, Group, Hcom, LamBind, Let,
    LetBind, Lhs, Misuse, MisuseKind, Module, Node, OpHead, Pat, PatHead, Tube, TuplePattern, Var,
};
use crate::incr::key::{GroupKey, NoKey};
use crate::names::{NameRef, NameTable};
use crate::scope::{Clause, ClauseLhs, DataDecl, ModuleId, RecordDecl, Scoped, ScopedKind};
use crate::session::entry::Built;
use crate::span::Span;
use crate::token::TokIx;

struct Re<'a, 'n, 's> {
    names: &'n NameTable<'s, 'static>,
    src: &'a Ast,
    /// when set, binders are generated in the place of written ones ([`Twin`])
    twin: Option<&'a Twin>,
}

/// Where a rebuilding places what it builds, if not where the text has it ([`moved`]).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum AtTickets {
    /// all of a group at one ticket
    One,
    /// all at one range of the text, its beginning
    OneRange,
    /// each place where the text has it, and no ticket, under a table that is marked as one that a host made
    Ranges,
    /// each place of the text at a ticket of its own
    Each,
    /// as [`AtTickets::Each`], but that the clauses' right sides stay where the text has them: a host's signature and patterns round an
    /// author's body
    AllButBodies,
}

/// The tickets of a rebuilding that places what it builds at tickets.
pub(super) struct Pool {
    pub how: AtTickets,
    /// those not yet used, the least last
    pub free: Vec<Span>,
    /// the group's one ticket
    pub one: Span,
    /// the ticket of each place of the text that has one
    pub given: crate::hash::Map<Span, Span>,
    /// in how many things that keep their places in the text the rebuilding stands: a body
    pub kept: u32,
    /// the rebuilding stands in a `mutual` block, whose members share the block's one ticket
    pub in_a_block: bool,
    /// how many places have been given as tickets
    pub moved: usize,
}

thread_local! {
    /// `Some` while a text is rebuilt at tickets.
    pub(super) static TICKETS: std::cell::RefCell<Option<Pool>> = const { std::cell::RefCell::new(None) };
}

/// Where the rebuilding places what the text has at `at`.
fn moved(at: Span) -> Span {
    TICKETS.with_borrow_mut(|pool| match pool {
        Some(pool) if pool.kept == 0 => {
            pool.moved += 1;
            match pool.how {
                AtTickets::One => pool.one,
                AtTickets::OneRange => Span::at(0),
                AtTickets::Ranges => at,
                AtTickets::Each | AtTickets::AllButBodies => {
                    let free = &mut pool.free;
                    *(pool.given.entry(at)).or_insert_with(|| free.pop().expect("tickets enough"))
                }
            }
        }
        _ => at,
    })
}

/// What `made` builds keeps its places in the text, if `keep`.
fn kept_in_the_text<T>(keep: bool, made: impl FnOnce() -> T) -> T {
    let by = u32::from(keep);
    TICKETS.with_borrow_mut(|pool| pool.iter_mut().for_each(|pool| pool.kept += by));
    let made = made();
    TICKETS.with_borrow_mut(|pool| pool.iter_mut().for_each(|pool| pool.kept -= by));
    made
}

/// For a rebuilding in which each λ's plain binder, each `let`'s, each explicit named binder of a Π and each variable of an explicit
/// pattern is GENERATED, with the written name as its hint: the variable made for each written binder.
#[derive(Default)]
pub(super) struct Twin(std::cell::RefCell<crate::hash::Map<ast::BinderId, Var<'static>>>);

impl Re<'_, '_, '_> {
    fn name(&self, t: TokIx) -> NameRef<'static> {
        self.names.of_token(t)
    }

    fn var(&self, t: TokIx) -> Var<'static> {
        // (a binder that the scope checker itself generated, for a nested action `(← t)`, is taken over as it is, token and all)
        if self.names.generated_ref(t).is_some() {
            return Var::for_test(NameRef::of_name_tok(t), self.names.toks().binder_id(t));
        }
        Var::of(self.names, self.name(t))
    }

    /// [`Re::var`] for a binder that may be a generated one.
    fn free(&self, t: TokIx) -> Var<'static> {
        let Some(twin) = self.twin else {
            return self.var(t);
        };
        let tk = self.names.toks();
        *twin
            .0
            .borrow_mut()
            .entry(tk.binder_id(t))
            .or_insert_with(|| {
                let (tokens, lines) = (tk.tokens(), crate::span::LineMap::new(tk.src()));
                let made = TokIx(tokens.end());
                let by = "a twin".into();
                tokens.grow(crate::token::one_unwritten(
                    tk.src(),
                    tk.text(t),
                    &by,
                    tk.span(t),
                    false,
                    &lines,
                ));
                Var::for_test(NameRef::of_name_tok(made), tk.binder_id(made))
            })
    }

    /// The variable that a use of `id` names.
    fn used(&self, id: ast::BinderId) -> Var<'static> {
        let twin = self.twin.and_then(|twin| twin.0.borrow().get(&id).copied());
        // (a use is made from a `Var`; the test makes one whose id is the use's own)
        twin.unwrap_or_else(|| Var::for_test(self.name(TokIx(0)), id))
    }

    fn blank(&self, t: TokIx) -> build::Blank<'static> {
        build::Blank::for_test(self.var(t))
    }

    /// The variable a use names: the builder makes a use from the binder's occurrence, and the
    /// scoped tree holds the binder's id, the place of that occurrence; any occurrence at that
    /// place gives the same variable.
    fn var_at(&self, id: ast::BinderId, g: &mut Group<'static>, at: Span) -> Node {
        g.local(self.used(id), at)
    }

    fn dim(&self, d: ast::Dim) -> build::Dim<'static> {
        match d {
            ast::Dim::Zero => build::Dim::ZERO,
            ast::Dim::One => build::Dim::ONE,
            ast::Dim::Var(id) => build::Dim::var(self.used(id)),
        }
    }

    fn cof(&self, g: &mut Group<'static>, c: &ast::Cof, at: Span) -> build::Cof<'static> {
        match c {
            ast::Cof::Eq(r, s) => build::Cof::eq(self.dim(*r), self.dim(*s)),
            ast::Cof::And(a, b) => {
                let (a, b) = (self.cof(g, a, at), self.cof(g, b, at));
                g.cof_and(a, b, at)
            }
            ast::Cof::Or(a, b) => {
                let (a, b) = (self.cof(g, a, at), self.cof(g, b, at));
                g.cof_or(a, b, at)
            }
            ast::Cof::Forall(i, body) => {
                let body = self.cof(g, body, at);
                g.cof_forall(self.var(*i), body, at)
            }
            ast::Cof::Var(id) => build::Cof::var(self.used(*id)),
        }
    }

    fn level(&self, g: &mut Group<'static>, l: &ast::Level, at: Span) -> build::Level {
        match l {
            ast::Level::Num(n) => build::Level::num(*n),
            ast::Level::Param(k) => build::Level::param(*k),
            ast::Level::Blank => build::Level::blank(),
            ast::Level::Plus(l, n) => {
                let l = self.level(g, l, at);
                g.level_plus(l, *n, at)
            }
            ast::Level::Max(a, b) => {
                let (a, b) = (self.level(g, a, at), self.level(g, b, at));
                g.level_max(a, b, at)
            }
        }
    }

    fn faces(&self, g: &mut Group<'static>, fs: &[ast::Face]) -> Vec<Face<'static>> {
        fs.iter()
            .map(|f| Face {
                cof: self.cof(g, &f.cof, moved(f.cof_span)),
                at: moved(f.cof_span),
                body: self.tm(g, f.body),
            })
            .collect()
    }

    fn tubes(&self, g: &mut Group<'static>, ts: &[ast::Tube]) -> Vec<Tube<'static>> {
        ts.iter()
            .map(|t| Tube {
                cof: self.cof(g, &t.cof, moved(t.cof_span)),
                at: moved(t.cof_span),
                dim: self.var(t.dim),
                body: self.tm(g, t.body),
            })
            .collect()
    }

    fn tuple_pat(
        &self,
        g: &mut Group<'static>,
        p: &ast::TuplePat,
        at: Span,
    ) -> TuplePattern<'static> {
        match p {
            ast::TuplePat::Name(t) => TuplePattern::name(self.var(*t)),
            ast::TuplePat::Anon(t) => TuplePattern::anon(self.blank(*t)),
            ast::TuplePat::Tuple(ps) => {
                let ps = ps.iter().map(|p| self.tuple_pat(g, p, at)).collect();
                g.tuple_tuple(ps, at)
            }
            ast::TuplePat::Record(labels, ps) => {
                let fields = self.labeled(g, labels, ps, at);
                g.tuple_record(fields, at)
            }
        }
    }

    fn labeled(
        &self,
        g: &mut Group<'static>,
        labels: &ast::Labels,
        ps: &[ast::TuplePat],
        at: Span,
    ) -> crate::build::RecordPattern<'static> {
        let fields = (labels.iter().zip(ps))
            .map(|(l, p)| (self.name(*l), self.tuple_pat(g, p, at)))
            .collect();
        let rest = labels.rest;
        crate::build::RecordPattern { fields, rest }
    }

    fn pat_head(&self, h: &ast::PatHead) -> PatHead<'static> {
        match h {
            ast::PatHead::Con(cs) => PatHead::Con(cs.clone()),
            ast::PatHead::Sibling(t) => PatHead::Sibling(self.name(*t)),
            ast::PatHead::Def(g) | ast::PatHead::As(g, _) => PatHead::Def(*g),
            ast::PatHead::Rest => PatHead::Rest,
        }
    }

    fn pat(&self, g: &mut Group<'static>, p: &ast::Pat, at: Span) -> Pat<'static> {
        match p {
            ast::Pat::Var(t) => Pat::var(self.free(*t)),
            ast::Pat::Anon(t) => Pat::anon(self.blank(*t)),
            ast::Pat::Hyp(x, h) => Pat::hyp(self.var(*x), self.var(*h)),
            ast::Pat::Tuple(ps) => {
                let ps = ps.iter().map(|p| self.pat(g, p, at)).collect();
                g.pat_tuple(ps, at)
            }
            ast::Pat::Record(span, labels, ps) => {
                let fields = (labels.iter().zip(ps))
                    .map(|(l, p)| (self.name(*l), self.pat(g, p, at)))
                    .collect();
                let rest = labels.rest;
                g.pat_record(crate::build::RecordPattern { fields, rest }, moved(*span))
            }
            ast::Pat::Con { con, span, pats } => {
                let span = moved(*span);
                let pats = pats.iter().map(|p| self.arg_pat(g, p, span)).collect();
                g.pat_con(self.pat_head(con), pats, span)
            }
        }
    }

    fn arg_pat(&self, g: &mut Group<'static>, p: &ast::ArgPat, at: Span) -> ArgPat<'static> {
        match p {
            ast::ArgPat::Explicit(p) => ArgPat::explicit(self.pat(g, p, at)),
            ast::ArgPat::Named(f, p) => {
                let p = match p {
                    // (the pun `{x}`: the label is the variable's name)
                    ast::Pat::Var(x) if f.tok == *x => Pat::var(self.var(*x)),
                    p => self.pat(g, p, at),
                };
                match f.instance {
                    true => ArgPat::instance(self.name(f.tok), p),
                    false => ArgPat::named(self.name(f.tok), p),
                }
            }
        }
    }

    fn binders(&self, g: &mut Group<'static>, bs: &[ast::Binder]) -> Vec<Bind<'static>> {
        self.binders_of(g, bs, false)
    }

    /// `of_a_pi`: they are a Π's, whose explicit ones may be generated.
    fn binders_of(
        &self,
        g: &mut Group<'static>,
        bs: &[ast::Binder],
        of_a_pi: bool,
    ) -> Vec<Bind<'static>> {
        let var = |b: &ast::Binder, n: TokIx| match of_a_pi && b.kind == ast::BinderKind::Explicit {
            true => self.free(n),
            false => self.var(n),
        };
        bs.iter()
            .map(|b| match (b.name, b.repeats) {
                (Some(n), true) => Bind::Again { name: var(b, n) },
                (Some(n), false) => Bind::Named {
                    name: var(b, n),
                    kind: b.kind,
                    ty: self.tm(g, b.ty),
                },
                (None, _) => Bind::Domain {
                    kind: b.kind,
                    ty: self.tm(g, b.ty),
                    marker: moved(b.marker.expect("an anonymous binder has its marker")),
                },
            })
            .collect()
    }

    fn head(&self, g: &mut Group<'static>, h: &ast::Head, at: Span) -> Node {
        match h {
            ast::Head::Local(id) => self.var_at(*id, g, at),
            ast::Head::Global(x, passes) => g.global_at(*x, passes.clone(), at),
            ast::Head::FromOutside(x) => g.global_from_outside(*x, at),
            ast::Head::Con(cs) => g.constructor_ref(cs.clone(), at),
            ast::Head::Sibling(t) => g.sibling(self.name(*t), at),
            ast::Head::Where(t) => g.where_ref(self.name(*t), at),
            ast::Head::Hole { name, contents } => {
                let contents = contents.map(|c| self.tm(g, c));
                g.hole(name.map(|n| self.name(n)), contents, at)
            }
            ast::Head::Placeholder => g.placeholder(at),
            ast::Head::Derived(it) => {
                g.derived_at(it.sort, it.which, (it.from_outside, it.passes.clone()), at)
            }
            ast::Head::Opened { .. } => panic!("a finished group holds no opened marker"),
            ast::Head::ProjOf { .. } => {
                panic!(
                    "the scope checker makes an opened name's projection only as an operator's head"
                )
            }
        }
    }

    fn tm(&self, g: &mut Group<'static>, t: TmRef) -> Node {
        let at = moved(self.src.span(t));
        match self.src.get(t) {
            Tm::Head(h) => self.head(g, h, at),
            Tm::App(f, arg) => {
                let f = self.tm(g, *f);
                let arg = match arg {
                    ast::Arg::Explicit(a) => Argument::Explicit(self.tm(g, *a)),
                    ast::Arg::Named(n, a) if n.instance => {
                        Argument::Instance(self.name(n.tok), self.tm(g, *a))
                    }
                    ast::Arg::Named(n, a) => Argument::Named(self.name(n.tok), self.tm(g, *a)),
                    ast::Arg::Levels(ls) => {
                        Argument::Levels(ls.iter().map(|l| self.level(g, l, at)).collect())
                    }
                };
                g.app(f, arg, at)
            }
            Tm::OpApp { op, parts, args } => {
                let op = match op {
                    ast::Head::Local(id) => OpHead::Local(self.used(*id)),
                    ast::Head::Global(x, passes) => OpHead::GlobalAt(*x, passes.clone()),
                    ast::Head::Con(cs) => OpHead::Con(cs.clone()),
                    ast::Head::Sibling(t) => OpHead::Sibling(self.name(*t)),
                    ast::Head::Where(t) => OpHead::Where(self.name(*t)),
                    ast::Head::ProjOf { of, field } => OpHead::ProjOf {
                        of: self.tm(g, *of),
                        field: self.name(*field),
                    },
                    other => panic!("an operator's head is {other:?}"),
                };
                let args = args.iter().map(|a| a.map(|a| self.tm(g, a))).collect();
                let parts = parts.iter().map(|at| moved(*at)).collect();
                g.op_app(op, parts, args, at)
            }
            Tm::Proj(e, f) => {
                let e = self.tm(g, *e);
                g.proj(e, self.name(*f), at)
            }
            Tm::ProjN(e, k, _) => {
                let e = self.tm(g, *e);
                g.proj_n(e, *k, at)
            }
            Tm::Lam(bs, body) => {
                let (bs, body) = self.src.whole_lambda(bs, *body, false);
                let binds = bs
                    .iter()
                    .map(|b| match b {
                        ast::LamBinder::Name(t) => LamBind::Name(self.free(*t)),
                        ast::LamBinder::Anon(t) => LamBind::Anon(self.blank(*t)),
                        ast::LamBinder::Implicit { field, name } if field.instance => {
                            LamBind::Instance {
                                field: self.name(field.tok),
                                name: self.var(*name),
                            }
                        }
                        ast::LamBinder::Implicit { field, name } => LamBind::Implicit {
                            field: self.name(field.tok),
                            name: self.var(*name),
                        },
                        ast::LamBinder::Typed {
                            name,
                            repeats: true,
                            ..
                        } => LamBind::TypedAgain {
                            name: self.var(*name),
                        },
                        ast::LamBinder::Typed { name, ty, .. } => LamBind::Typed {
                            name: self.var(*name),
                            ty: self.tm(g, *ty),
                        },
                        ast::LamBinder::Tuple(ps) => {
                            LamBind::Tuple(ps.iter().map(|p| self.tuple_pat(g, p, at)).collect())
                        }
                        ast::LamBinder::Record(labels, ps) => {
                            LamBind::Record(self.labeled(g, labels, ps, at))
                        }
                        ast::LamBinder::Annotated { labels, parts, ty } => {
                            let ty = self.tm(g, *ty);
                            match labels {
                                None => LamBind::AnnotatedTuple(
                                    parts.iter().map(|p| self.tuple_pat(g, p, at)).collect(),
                                    ty,
                                ),
                                Some(labels) => {
                                    LamBind::AnnotatedRecord(self.labeled(g, labels, parts, at), ty)
                                }
                            }
                        }
                    })
                    .collect();
                let body = self.tm(g, body);
                g.lam(binds, body, at)
            }
            Tm::Pi(bs, cod) => {
                let binds = self.binders_of(g, bs, true);
                let cod = self.tm(g, *cod);
                g.pi(binds, cod, at)
            }
            Tm::Ext(dims, ty, fs) => {
                let dims = dims.iter().map(|d| self.var(*d)).collect();
                let ty = self.tm(g, *ty);
                let fs = self.faces(g, fs);
                g.ext(dims, ty, fs, at)
            }
            Tm::Sub(ty, fs) => {
                let ty = self.tm(g, *ty);
                let fs = self.faces(g, fs);
                g.sub(ty, fs, at)
            }
            Tm::Times(bs) => {
                let binds = self.binders(g, bs);
                g.times(binds, at)
            }
            Tm::RecTy(bs, labels) => {
                let fields = (bs.iter().zip(labels)).map(|(b, label)| {
                    let x = self.var(b.name.expect("a binder"));
                    (self.name(*label), x, self.tm(g, b.ty))
                });
                let fields = fields.collect();
                g.record_type_as(fields, at)
            }
            Tm::Tuple(es) => {
                let es = es.iter().map(|e| self.tm(g, *e)).collect();
                g.tuple(es, at)
            }
            Tm::RecordLit(fs) => {
                let fs = fs
                    .iter()
                    .map(|(n, e)| (self.name(*n), self.tm(g, *e)))
                    .collect();
                g.record_lit(fs, at)
            }
            Tm::RecordUpdate(of, fs) => {
                let of = self.tm(g, *of);
                let fs = fs
                    .iter()
                    .map(|(n, e)| (self.name(*n), self.tm(g, *e)))
                    .collect();
                g.record_update(of, fs, at)
            }
            Tm::Let { pat, ty, val, body } => {
                let pat = match pat {
                    ast::LetPat::Name(t) => LetBind::Name(self.free(*t)),
                    ast::LetPat::Instance(t) => LetBind::Instance(self.free(*t)),
                    ast::LetPat::Arguments(t) => LetBind::Arguments(self.free(*t)),
                    ast::LetPat::Tuple(ps) => {
                        LetBind::Tuple(ps.iter().map(|p| self.tuple_pat(g, p, at)).collect())
                    }
                    ast::LetPat::Record(labels, ps) => {
                        LetBind::Record(self.labeled(g, labels, ps, at))
                    }
                };
                let parts = Let {
                    pat,
                    ty: ty.map(|t| self.tm(g, t)),
                    value: self.tm(g, *val),
                    body: self.tm(g, *body),
                };
                g.let_(parts, at)
            }
            Tm::Unfold(unfolding, body) => {
                let body = self.tm(g, *body);
                g.unfold_in(unfolding.clone(), body, at)
            }
            Tm::Type(l) => {
                let l = self.level(g, l, at);
                g.universe(l, at)
            }
            Tm::I => g.interval(at),
            Tm::F => g.cofibrations(at),
            Tm::Prf(c) => {
                let c = self.cof(g, c, at);
                g.prf(c, at)
            }
            Tm::Dim(d) => g.dim(self.dim(*d), at),
            Tm::Numeral(digits) => g.numeral(digits, at),
            Tm::Text(written) => {
                g.text(&antt_text::quoted::read(written).expect("one spelling"), at)
            }
            Tm::Refused(refusal) => g.refused((**refusal).clone()),
            Tm::Cof(c) => {
                let c = self.cof(g, c, at);
                g.cof(c, at)
            }
            Tm::Sys(fs) => {
                let fs = self.faces(g, fs);
                g.sys(fs, at)
            }
            Tm::Coe {
                kind,
                r,
                s,
                dim,
                line,
                body,
            } => {
                let parts = Coe {
                    from: self.tm(g, *r),
                    to: self.tm(g, *s),
                    dim: self.var(*dim),
                    line: self.tm(g, *line),
                    body: self.tm(g, *body),
                };
                match kind {
                    Coercion::Coe => g.coe(parts, at),
                    Coercion::Formal => g.fcoe(parts, at),
                    Coercion::Total => g.tcoe(parts, at),
                }
            }
            Tm::Hcom { r, s, cap, tubes } => {
                let parts = Hcom {
                    from: self.tm(g, *r),
                    to: self.tm(g, *s),
                    cap: self.tm(g, *cap),
                    tubes: self.tubes(g, tubes),
                };
                g.hcom(parts, at)
            }
            Tm::Com {
                r,
                s,
                dim,
                line,
                cap,
                tubes,
            } => {
                let parts = Com {
                    from: self.tm(g, *r),
                    to: self.tm(g, *s),
                    dim: self.var(*dim),
                    line: self.tm(g, *line),
                    cap: self.tm(g, *cap),
                    tubes: self.tubes(g, tubes),
                };
                g.com(parts, at)
            }
            Tm::V(a) => {
                let a = a.map(|x| self.tm(g, x));
                g.v(a, at)
            }
            Tm::Vin(a) => {
                let a = a.map(|x| self.tm(g, x));
                g.vin(a, at)
            }
            Tm::Vproj(a) => {
                let a = a.map(|x| self.tm(g, x));
                g.vproj(a, at)
            }
            Tm::InS(e) => {
                let e = self.tm(g, *e);
                g.in_s(e, at)
            }
            Tm::OutS(e) => {
                let e = self.tm(g, *e);
                g.out_s(e, at)
            }
            Tm::Tactic {
                tactic,
                shape,
                name_at,
                args,
                options,
                own,
            } => {
                let args = args.iter().map(|a| self.tm(g, *a)).collect();
                let options = (options.iter())
                    .map(|(which, n)| (*which as usize, *n))
                    .collect();
                let name_at = moved(*name_at);
                let call = g.tactic_with(*tactic, *shape as usize, name_at, args, options, at);
                match own.map(|set| self.src.get(set)) {
                    Some(Tm::Head(ast::Head::Global(set, ..))) => {
                        g.with_its_own_set(call, *set, name_at)
                    }
                    _ => call,
                }
            }
            Tm::Back(e) => {
                let e = self.tm(g, *e);
                g.back(e, at)
            }
            Tm::Brought { .. } => unreachable!("the session's own, made after a group is built"),
            Tm::Elim {
                scrut,
                motives,
                cases,
            } => {
                let scrut = scrut.map(|s| self.tm(g, s));
                let motives = motives.iter().map(|m| self.tm(g, *m)).collect();
                let cases = cases
                    .iter()
                    .map(|c| Case {
                        con: self.pat_head(&c.con),
                        at: moved(c.con_span),
                        pats: c
                            .pats
                            .iter()
                            .map(|p| self.arg_pat(g, p, moved(c.con_span)))
                            .collect(),
                        body: self.tm(g, c.body),
                    })
                    .collect();
                g.elim(scrut, motives, cases, at)
            }
            other @ (Tm::PatVar(_)
            | Tm::PatAnon(_)
            | Tm::PatHyp(..)
            | Tm::PatTuple(_)
            | Tm::PatNest(_)) => panic!("a pattern transient is reachable: {other:?}"),
        }
    }
}

/// The level names of `g` that its module blocks do not account for, as name occurrences.
fn names_of(names: &NameTable<'_, 'static>, toks: &[TokIx]) -> Vec<NameRef<'static>> {
    toks.iter().map(|t| names.of_token(*t)).collect()
}

/// The module blocks built so far, by the scope checker's number for each: a block's header is built
/// once and every group of its body is given it.
pub(super) type Blocks = crate::hash::Map<crate::scope::ModuleId, Module<'static>>;

/// `g` built again through the builder's formers.
pub(super) fn rebuild(
    b: &mut Builder<'static>,
    blocks: &mut Blocks,
    names: &NameTable<'_, 'static>,
    g: &Scoped,
    twin: Option<&Twin>,
) -> Result<Built<'static>, Misuse> {
    // (each group has a ticket of its own; a `mutual` block is one group)
    TICKETS.with_borrow_mut(|pool| {
        if let Some(pool) = pool
            && pool.kept == 0
            && !pool.in_a_block
        {
            pool.one = pool.free.pop().expect("tickets enough");
        }
    });
    if let ScopedKind::Mutual(ms) = &g.kind {
        let in_a_block = |now: bool| {
            TICKETS.with_borrow_mut(|pool| pool.iter_mut().for_each(|pool| pool.in_a_block = now));
        };
        in_a_block(true);
        let members = ms
            .iter()
            .map(|m| rebuild(b, blocks, names, m, twin))
            .collect::<Result<Vec<_>, _>>();
        in_a_block(false);
        let levels = names_of(names, &g.levels);
        return build::mutual_with(&levels, members?, g.private, g.sealing.clone());
    }
    let re = Re {
        names,
        src: &g.ast,
        twin,
    };
    // the enclosing module blocks, each built once as a header of its own
    let bounds = |to: &mut Group<'static>, of: std::ops::Range<usize>| {
        for (k, least) in g.ast.level_bounds() {
            if of.contains(&(*k as usize)) {
                let least = re.level(to, least, Span::default());
                to.level_at_least(*k, least, Span::default());
            }
        }
    };
    let mut lev = 0usize;
    for (id, binders, nlev) in &g.modules {
        let own = names_of(names, &g.levels[lev..lev + *nlev as usize]);
        lev += *nlev as usize;
        if blocks.contains_key(id) {
            continue;
        }
        // (a number the scope checker gave to a block no group of which is rebuilt here, a refused
        // header's for one: begin and drop a header for each, so that this block takes its own)
        let mut h = if *id == ModuleId::OF_THE_LINE {
            b.module_line(&own)
        } else {
            let mut counted = blocks.sorted().filter(|it| *it.0 != ModuleId::OF_THE_LINE);
            for _ in counted.next_back().map_or(0, |(k, _)| k.0 + 1)..id.0 {
                drop(b.module_group(&[]));
            }
            b.module_group(&own)
        };
        bounds(&mut h, lev - *nlev as usize..lev);
        let params = re.binders(&mut h, binders);
        let at = binders
            .first()
            .map_or(Span::default(), |x| g.ast.span(x.ty));
        blocks.insert(*id, h.module_header(params, moved(at))?);
    }
    let mods: Vec<&Module<'static>> = g.modules.iter().map(|(id, _, _)| &blocks[id]).collect();
    let mut gr = b.group(&names_of(names, &g.levels), &mods);
    // (the scope checker reads them off its text, for what is printed: no front end gives them)
    gr.set_opened(g.opened.clone());
    bounds(&mut gr, lev..g.levels.len());
    group_into(b, names, g, &re, &mut gr)?;
    close(names, g, &re, gr)
}

/// The clauses, constructor lines, fields and the rest of `g` put into `gr` (its closer follows).
fn group_into(
    b: &mut Builder<'static>,
    names: &NameTable<'_, 'static>,
    g: &Scoped,
    re: &Re<'_, '_, '_>,
    gr: &mut Group<'static>,
) -> Result<(), Misuse> {
    for (n, f) in &g.fixities {
        gr.fixity(names.of_token(*n), *f);
    }
    match &g.kind {
        ScopedKind::Function { clauses, .. } => {
            for c in clauses {
                // (first, since a twin's variables are made where they are bound, and the `where` block uses them)
                let lhs = match &c.lhs {
                    ClauseLhs::Alias => Lhs::Alias,
                    ClauseLhs::Patterns { pats, head_parts } => Lhs::Patterns {
                        pats: (pats.iter())
                            .map(|p| re.arg_pat(gr, p, moved(c.span)))
                            .collect(),
                        head_parts: head_parts.iter().map(|at| moved(*at)).collect(),
                    },
                };
                let mut wheres = Vec::new();
                for w in &c.where_ {
                    let ScopedKind::Function { name, ty, .. } = &w.kind else {
                        panic!("a where-group is a function")
                    };
                    let wre = Re {
                        names,
                        src: &w.ast,
                        twin: re.twin,
                    };
                    let mut wg = b.group(&names_of(names, &w.levels), &[]);
                    group_into(b, names, w, &wre, &mut wg)?;
                    if w.sealing.instance {
                        wg.set_instance();
                    }
                    let ty = wre.tm(&mut wg, *ty);
                    wheres.push(wg.where_function(names.of_token(*name), ty)?);
                }
                let bodies_stay = TICKETS.with_borrow(|pool| {
                    (pool.as_ref()).is_some_and(|pool| pool.how == AtTickets::AllButBodies)
                });
                let body = kept_in_the_text(bodies_stay, || re.tm(gr, c.body));
                gr.clause(lhs, body, wheres, moved(c.span));
            }
        }
        ScopedKind::Data(d) => {
            for c in &d.cons {
                let ty = re.tm(gr, c.ty);
                gr.constructor_decl(&names_of(names, &c.names), ty);
            }
        }
        ScopedKind::Record(r) => {
            for (k, (f, ty)) in r.fields.iter().enumerate() {
                let ty = re.tm(gr, *ty);
                let x = re.var(r.field_binders[k]);
                gr.field_decl_as(re.name(*f), x, ty, r.field_fixities[k]);
                if !r.field_public[k] {
                    gr.last_field_is_private();
                }
                if let Some(line) = &r.field_opened[k] {
                    let name = |n: &crate::scope::OpenedName| build::Opened {
                        field: re.name(n.field),
                        name: re.name(n.name),
                    };
                    for n in &line.names {
                        let under: Vec<_> = n.under.iter().map(|field| re.name(*field)).collect();
                        gr.opens_under(&under, &[name(n)]);
                    }
                    gr.last_field_is_opened(line.public);
                    for (n, own) in line.names.iter().zip(&line.fixities) {
                        own.inspect(|own| gr.listed_name_has(re.name(n.name), *own));
                    }
                    // (a host asks nothing ahead, and has no former for the answer)
                    let rebuilt = gr.last_line();
                    rebuilt.ahead = line.ahead;
                    (rebuilt.names.iter_mut().zip(&line.names))
                        .for_each(|(n, its)| n.ahead = its.ahead);
                }
            }
        }
        ScopedKind::Open { .. } | ScopedKind::Ruleset { .. } | ScopedKind::Mutual(_) => {}
    }
    Ok(())
}

/// Whether the builder can say `g`.
pub(super) fn expressible(g: &Scoped) -> bool {
    match &g.kind {
        ScopedKind::Mutual(ms) => ms.iter().all(expressible),
        ScopedKind::Function { clauses, .. } => {
            // (a host has no former for an `open` line of a `where` block)
            let a_function = |w: &Scoped| !matches!(w.kind, ScopedKind::Open { .. });
            (clauses.iter().flat_map(|c| &c.where_)).all(|w| a_function(w) && expressible(w))
        }
        _ => true,
    }
}

fn close(
    names: &NameTable<'_, 'static>,
    g: &Scoped,
    re: &Re<'_, '_, '_>,
    mut gr: Group<'static>,
) -> Result<Built<'static>, Misuse> {
    if g.private {
        gr.set_private();
    }
    // (an axiom's closer says all of it, and so does a bundle's)
    if g.sealing.opaque && !g.sealing.axiom && !g.sealing.bundle {
        gr.set_abstract();
    }
    if g.sealing.unfoldable && !g.sealing.bundle {
        gr.set_unfoldable();
    }
    for (at, unfolded) in &g.sealing.unfolding {
        gr.unfold(*unfolded, *at);
    }
    if g.sealing.no_help {
        gr.no_unfolding_help();
    }
    if g.sealing.pattern {
        gr.set_pattern();
    }
    if g.sealing.instance {
        gr.set_instance();
    }
    match &g.kind {
        ScopedKind::Function { name, ty, .. } if g.sealing.axiom => {
            let ty = re.tm(&mut gr, *ty);
            gr.axiom(names.of_token(*name), ty)
        }
        ScopedKind::Function { name, ty, .. } if g.sealing.bundle => {
            gr.bundle(names.of_token(*name), moved(g.ast.span(*ty)))
        }
        ScopedKind::Function { name, ty, .. } => {
            let ty = re.tm(&mut gr, *ty);
            gr.function(names.of_token(*name), ty)
        }
        ScopedKind::Data(d) => {
            let params = re.binders(&mut gr, &d.params);
            let ty = re.tm(&mut gr, d.ty);
            gr.data(names.of_token(d.name), params, ty)
        }
        ScopedKind::Record(r) => {
            let params = re.binders(&mut gr, &r.params);
            let ty = re.tm(&mut gr, r.ty);
            gr.record(names.of_token(r.name), params, ty)
        }
        ScopedKind::Open {
            record,
            openee,
            names: opened,
            defines,
        } => {
            let openee = re.tm(&mut gr, *openee);
            for n in opened {
                let under: Vec<_> = n.under.iter().map(|f| names.of_token(*f)).collect();
                let (field, name) = (names.of_token(n.field), names.of_token(n.name));
                gr.opens_under(&under, &[build::Opened { field, name }]);
            }
            match defines {
                None => gr.open_record(*record, openee, &[]),
                Some(name) => {
                    let name = (names.generated_ref(*name))
                        .expect("the scope checker declares the value by a generated name");
                    match opened.is_empty() {
                        true => gr.arguments(openee, name),
                        false => gr.open_value(*record, openee, &[], name),
                    }
                }
            }
        }
        ScopedKind::Ruleset { name, list } => {
            let list = re.tm(&mut gr, *list);
            gr.ruleset(names.of_token(*name), list)
        }
        ScopedKind::Mutual(_) => unreachable!("taken apart above"),
    }
}

/// `g` with its arena in a fixed order (each root's nodes after their children, the roots in the
/// order the group lists them) and nodes no root reaches dropped: what two makers of the same tree
/// must agree on.
pub(super) fn canon(g: &Scoped) -> Scoped {
    fn go(old: &Ast, t: TmRef, new: &mut Ast, memo: &mut [Option<TmRef>]) -> TmRef {
        if let Some(r) = memo[t.0 as usize] {
            return r;
        }
        let mut tm = old.get(t).clone();
        tm.map_refs(&mut |r| *r = go(old, *r, new, memo));
        let r = new.push(old.span(t), tm);
        memo[t.0 as usize] = Some(r);
        r
    }
    let mut out = g.clone();
    let mut new = Ast::default();
    let mut memo = vec![None; g.ast.len()];
    {
        let mut fix = |r: &mut TmRef| *r = go(&g.ast, *r, &mut new, &mut memo);
        // (block numbers are compared: the builder numbers blocks by their headers, as the scope
        // checker does, and a key hashes the number)
        for (_, binders, _) in out.modules.iter_mut() {
            binders.iter_mut().for_each(|b| fix(&mut b.ty));
        }
        match &mut out.kind {
            ScopedKind::Function { ty, clauses, .. } => {
                fix(ty);
                for c in clauses {
                    fix(&mut c.body);
                    c.where_ = c.where_.iter().map(canon).collect();
                }
            }
            ScopedKind::Data(d) => {
                d.params.iter_mut().for_each(|b| fix(&mut b.ty));
                fix(&mut d.ty);
                d.cons.iter_mut().for_each(|c| fix(&mut c.ty));
            }
            ScopedKind::Record(r) => {
                r.params.iter_mut().for_each(|b| fix(&mut b.ty));
                fix(&mut r.ty);
                r.fields.iter_mut().for_each(|(_, t)| fix(t));
            }
            ScopedKind::Mutual(ms) => {
                *ms = ms.iter().map(canon).collect();
            }
            ScopedKind::Open { openee, .. } => fix(openee),
            ScopedKind::Ruleset { list, .. } => fix(list),
        }
    }
    out.ast = new;
    out
}

/// Every surface fixture and library module, scoped by antt's own scope checker and submitted
/// group by group to the session's entry, once as the scope checker made each group and once
/// built again through the builder: every rebuilt group is the same tree, and the two runs report
/// every declaration alike.
#[test]
#[ignore = "a minute or more: devloop.sh runs it without --landing"]
fn every_group_of_the_fixtures_and_the_library_is_rebuilt_the_same() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let mut files: Vec<std::path::PathBuf> = Vec::new();
    for dir in [
        "fixtures/surface/accept",
        "fixtures/surface/reject",
        "fixtures/surface/report",
        "lib/src",
    ] {
        let mut dirs = vec![root.join(dir)];
        while let Some(d) = dirs.pop() {
            for e in std::fs::read_dir(&d).unwrap_or_else(|e| panic!("{}: {e}", d.display())) {
                let p = e.expect("entry").path();
                if p.is_dir() {
                    dirs.push(p);
                } else if p.extension().is_some_and(|x| x == "antt") {
                    files.push(p);
                }
            }
        }
    }
    let (groups, skipped, n) = replay_all(files, None);
    assert!(
        groups > 1_000,
        "only {groups} groups rebuilt over {n} files ({skipped} files could not be driven)"
    );
    // (a file that does not lex, lay out or parse has no groups to rebuild)
    assert!(
        skipped * 4 < n,
        "{skipped} of {n} files could not be driven"
    );
}

/// What a `mutual` block says of unfolding goes through the builder too (`build::mutual_with`): the two fixtures that hold
/// blocks of every kind, by name, so that this is seen whatever else the test above reads.
#[test]
fn what_a_block_says_of_unfolding_is_rebuilt_the_same() {
    let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../fixtures/surface/accept/opaque");
    for name in [
        "AMutualBlockUnfoldsAsAWhole",
        "MutualBlocksInAModuleBlockAndWithHelpers",
    ] {
        let file = dir.join(format!("{name}.antt"));
        let text = std::fs::read_to_string(&file).expect("readable");
        let (groups, driven) = antt_terms::with_large_stack(move |stack| {
            super::entry::replayed_through_the_builder(&file, &text, stack, None)
        });
        assert!(
            driven && groups >= 10,
            "{name}: {groups} groups, driven: {driven}"
        );
    }
}

/// The same over the three ported libraries, the largest body of realistic antt there is. Their
/// modules import one another deeply, so the runs share a cache directory: a module's imports are
/// elaborated once and loaded from their checked form after that (the module driven is itself
/// never cached, so each is scoped, rebuilt and elaborated in full both times). 48 minutes: not part of every run; run it by name when `build.rs` or the scoped tree changes
/// (`cargo test -p antt-elab --lib -- --ignored every_group_of_the_ported`).
#[test]
#[ignore = "about 48 minutes: run by name when build.rs or the scoped tree changes"]
fn every_group_of_the_ported_libraries_is_rebuilt_the_same() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let mut files: Vec<std::path::PathBuf> = Vec::new();
    for dir in [
        "port/cubical/src",
        "port/collections/src",
        "port/seplogic/src",
    ] {
        let mut dirs = vec![root.join(dir)];
        while let Some(d) = dirs.pop() {
            for e in std::fs::read_dir(&d).unwrap_or_else(|e| panic!("{}: {e}", d.display())) {
                let p = e.expect("entry").path();
                if p.is_dir() {
                    dirs.push(p);
                } else if p.extension().is_some_and(|x| x == "antt") {
                    files.push(p);
                }
            }
        }
    }
    let cache = std::env::temp_dir().join(format!("antt-builder-replay-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&cache);
    let (groups, skipped, n) = replay_all(files, Some(cache.clone()));
    let _ = std::fs::remove_dir_all(&cache);
    assert!(n > 300, "found only {n} files");
    assert_eq!(skipped, 0, "every port module can be driven");
    assert!(
        groups > 5_000,
        "only {groups} groups rebuilt over {n} files"
    );
}

/// Each file driven with and without the builder; how many groups were rebuilt, how many files
/// could not be driven, and how many files there were. Without a cache folder no file's run depends
/// on another's, so they are driven at most 16 at a time: one after another they took seven minutes,
/// four times as long as any other test of this crate that runs by default. With a cache folder they
/// go one after another, since there a file is meant to find its imports checked by the files before it.
fn replay_all(
    mut files: Vec<std::path::PathBuf>,
    cache: Option<std::path::PathBuf>,
) -> (usize, usize, usize) {
    files.sort();
    assert!(files.len() > 50, "found only {} files", files.len());
    let workers = match cache {
        Some(_) => 1,
        None => std::thread::available_parallelism().map_or(4, |n| n.get().min(16)),
    };
    let next = std::sync::atomic::AtomicUsize::new(0);
    let counted = std::sync::Mutex::new((0usize, 0usize));
    // (a worker that panics fails the test: the scope panics once the others have ended)
    std::thread::scope(|scope| {
        for _ in 0..workers {
            scope.spawn(|| {
                while let Some(f) =
                    files.get(next.fetch_add(1, std::sync::atomic::Ordering::Relaxed))
                {
                    let text = std::fs::read_to_string(f).expect("readable");
                    let (p, dir) = (f.clone(), cache.clone());
                    let (n, ok) = antt_terms::with_large_stack(move |stack| {
                        super::entry::replayed_through_the_builder(&p, &text, stack, dir)
                    });
                    let mut counted = counted.lock().unwrap();
                    counted.0 += n;
                    counted.1 += usize::from(!ok);
                }
            });
        }
    });
    let (groups, skipped) = counted.into_inner().unwrap();
    (groups, skipped, files.len())
}

fn tiny() -> (&'static str, NameTable<'static, 'static>) {
    let src = "x y z";
    (src, NameTable::unbranded(src))
}

#[test]
fn the_nodes_of_a_group_have_different_numbers() {
    let at = Span::new(0, 1);
    let mut b = Builder::alone(antt_terms::StackBudget::UNLIMITED);
    let mut g = b.group(&[], &[]);
    let (one, other) = (g.interval(at), g.interval(at));
    let mut numbers = vec![one.number(), other.number()];
    numbers.push(g.app(one, Argument::Explicit(other), at).number());
    numbers.sort_unstable();
    numbers.dedup();
    assert_eq!(numbers.len(), 3);
}

/// What the builder refuses as nodes are made: the first misuse sticks, with the place in the
/// front end's text and the Rust call, and only the closer reports it.
#[test]
fn a_misuse_sticks_and_the_closer_reports_it() {
    let (_, mut names) = tiny();
    let x = names.name(&nm("x"), Span::new(0, 1)).expect("a name");
    let z = names.name(&nm("z"), Span::new(4, 5)).expect("a name");
    let at = Span::new(0, 5);
    let kind = |r: Result<Built<'static>, Misuse>| r.expect_err("refused").kind;

    // a node of another group
    let mut b = Builder::alone(antt_terms::StackBudget::UNLIMITED);
    let (mut g1, mut g2) = (b.group(&[], &[]), b.group(&[], &[]));
    let foreign = g2.placeholder(at);
    let ty = g1.interval(at);
    let body = g1.app(foreign, Argument::Explicit(ty), at);
    g1.clause(Lhs::Alias, body, Vec::new(), at);
    assert!(g1.misuse().is_some());
    let ty = g1.interval(at);
    assert_eq!(kind(g1.function(x, ty)), MisuseKind::OtherGroup);
    let _ = g2;

    // a node of another group given to a closer (its number is past this group's arena)
    let mut big = b.group(&[], &[]);
    let mut foreign_ty = big.interval(at);
    for _ in 0..8 {
        foreign_ty = big.in_s(foreign_ty, at);
    }
    let mut small = b.group(&[], &[]);
    let body = small.interval(at);
    small.clause(Lhs::Alias, body, Vec::new(), at);
    assert_eq!(kind(small.function(x, foreign_ty)), MisuseKind::OtherGroup);
    let _ = big;

    // a shape the tree does not have
    let mut g = b.group(&[], &[]);
    let a = g.interval(at);
    let one = g.times(
        vec![Bind::Domain {
            kind: ast::BinderKind::Explicit,
            ty: a,
            marker: at,
        }],
        at,
    );
    g.clause(Lhs::Alias, one, Vec::new(), at);
    let ty = g.interval(at);
    assert!(matches!(kind(g.function(z, ty)), MisuseKind::WrongShape(_)));

    // a function with no clause
    let mut g = b.group(&[], &[]);
    let ty = g.interval(at);
    assert!(matches!(kind(g.function(z, ty)), MisuseKind::WrongShape(_)));

    // an axiom with a clause; one that is said to be abstract; one in a `mutual` block; a block that is said to be one
    let mut g = b.group(&[], &[]);
    let body = g.interval(at);
    g.clause(Lhs::Alias, body, Vec::new(), at);
    let ty = g.interval(at);
    assert!(matches!(kind(g.axiom(z, ty)), MisuseKind::WrongShape(_)));
    let mut g = b.group(&[], &[]);
    g.set_abstract();
    let ty = g.interval(at);
    assert!(matches!(kind(g.axiom(z, ty)), MisuseKind::WrongShape(_)));
    let mut g = b.group(&[], &[]);
    let ty = g.interval(at);
    let axiom = g.axiom(z, ty).expect("an axiom closes");
    assert!(axiom.scoped().sealing.axiom && axiom.scoped().sealing.opaque);
    assert!(matches!(
        kind(build::mutual(&[], vec![axiom], false)),
        MisuseKind::WrongShape(_)
    ));
    let said = crate::scope::Sealing {
        axiom: true,
        ..Default::default()
    };
    assert!(matches!(
        kind(build::mutual_with(&[], Vec::new(), false, said)),
        MisuseKind::WrongShape(_)
    ));

    // no advice on unfolding: a function's group holds it, and an axiom has no line to advise on
    let mut unhelped = |axiom: bool| {
        let mut g = b.group(&[], &[]);
        g.no_unfolding_help();
        let ty = g.interval(at);
        if axiom {
            return g.axiom(z, ty);
        }
        let body = g.interval(at);
        g.clause(Lhs::Alias, body, Vec::new(), at);
        g.function(z, ty)
    };
    assert!(unhelped(false).is_ok_and(|f| f.scoped().sealing.no_help));
    assert!(matches!(kind(unhelped(true)), MisuseKind::WrongShape(_)));

    // clauses given to a group that is closed as a data declaration
    let mut g = b.group(&[], &[]);
    let body = g.interval(at);
    g.clause(Lhs::Alias, body, Vec::new(), at);
    let ty = g.interval(at);
    assert!(matches!(
        kind(g.data(z, Vec::new(), ty)),
        MisuseKind::WrongShape(_)
    ));
}

/// An `open` is closed with its whole list, which has at least one name. The session holds the value's type to each listed field, so each enters the key,
/// with the groups that it stands in.
#[test]
fn an_open_holds_its_whole_list_and_its_key_each_field() {
    let (_, mut names) = tiny();
    let [x, y, z] = [("x", 0), ("y", 2), ("z", 4)].map(|(name, at)| {
        names
            .name(&nm(name), Span::new(at, at + 1))
            .expect("a name")
    });
    let at = Span::new(0, 5);
    let mut b = Builder::alone(antt_terms::StackBudget::UNLIMITED);
    let declared = Some(ast::GlobalId(0));
    let mut open = |record, list: &[build::Opened<'static>], defines: Option<NameRef<'static>>| {
        let mut g = b.group(&[], &[]);
        let value = g.global(ast::GlobalId(1), at);
        match defines {
            None => g.open_record(record, value, list),
            Some(name) => g.open_value(record, value, list, name),
        }
    };
    let bare = |name| build::Opened { field: name, name };
    for defines in [None, Some(z)] {
        let none = open(declared, &[], defines).expect_err("refused").kind;
        assert!(matches!(none, MisuseKind::WrongShape(_)));
    }
    let renamed = build::Opened { field: y, name: z };
    let lists: [&[_]; 3] = [&[bare(x)], &[bare(x), renamed], &[bare(x), bare(z)]];
    let [one, two, _] = lists.map(|list| open(declared, list, None).expect("closes"));
    let with_no_name = lists.map(|list| open(None, list, None).expect("closes"));
    let ScopedKind::Open { names: held, .. } = &two.scoped().kind else {
        panic!("an `open` was closed");
    };
    let toks = |n: &crate::scope::OpenedName| (n.field, n.name);
    assert_eq!(
        held.iter().map(toks).collect::<Vec<_>>(),
        [(x.tok(), x.tok()), (y.tok(), z.tok())]
    );
    assert_ne!(one, two);
    let name_of = |_: ast::GlobalId| -> std::sync::Arc<str> { "".into() };
    let key = |group: &Built<'static>| {
        let unlimited = antt_terms::StackBudget::UNLIMITED;
        (GroupKey::begin(names.toks(), &name_of, b"", unlimited).finish(group.scoped())).0
    };
    assert_ne!(key(&one), key(&two));
    let [x_alone, x_and_y, x_and_z] = with_no_name.each_ref().map(key);
    assert_ne!(x_alone, key(&one));
    assert_ne!(x_alone, x_and_y);
    // (`y as z` against `z`: the field counts, and not the name that it gets)
    assert_ne!(x_and_y, x_and_z);
    let mut g = b.group(&[], &[]);
    let value = g.global(ast::GlobalId(1), at);
    g.opens_under(&[y], &[bare(x)]);
    let under_y = g.open_record(None, value, &[]).expect("closes");
    assert_ne!(x_alone, key(&under_y));
    // (no other closer takes such names)
    let mut g = b.group(&[], &[]);
    let list = g.global(ast::GlobalId(1), at);
    g.opens_under(&[y], &[bare(x)]);
    let stray = g.ruleset(z, list).expect_err("refused").kind;
    assert!(matches!(stray, MisuseKind::WrongShape(_)));
}

/// Three groups that differ only in which coercion they hold are three trees with three keys.
#[test]
fn which_coercion_a_group_holds_enters_its_key() {
    let (_, mut names) = tiny();
    let x = names.name(&nm("x"), Span::new(0, 1)).expect("a name");
    let y = Var::named(&mut names, &nm("y"), Span::new(2, 3)).expect("a name");
    let at = Span::new(0, 5);
    let mut b = Builder::alone(antt_terms::StackBudget::UNLIMITED);
    type Former = fn(&mut Group<'static>, Coe<'static>, Span) -> Node;
    let formers: [Former; 3] = [Group::coe, Group::fcoe, Group::tcoe];
    let built = formers.map(|former| {
        let mut g = b.group(&[], &[]);
        let [from, to, line, body] = [(); 4].map(|()| g.interval(at));
        let parts = Coe {
            from,
            to,
            dim: y,
            line,
            body,
        };
        let coercion = former(&mut g, parts, at);
        g.clause(Lhs::Alias, coercion, Vec::new(), at);
        let ty = g.interval(at);
        g.function(x, ty).expect("closes")
    });
    let name_of = |_: ast::GlobalId| -> std::sync::Arc<str> { "".into() };
    let keys = built.each_ref().map(|group| {
        let unlimited = antt_terms::StackBudget::UNLIMITED;
        (GroupKey::begin(names.toks(), &name_of, b"", unlimited).finish(group.scoped())).0
    });
    for (one, other) in [(0, 1), (0, 2), (1, 2)] {
        assert_ne!(built[one], built[other]);
        assert_ne!(keys[one], keys[other]);
    }
}

/// The labels of a record type with no name are a part of the type. So two groups that differ in a label alone have two keys, and two likenesses, where
/// a binder's name is left out. The name of a `×` type's component is a binder's and no label: two keys, one likeness.
#[test]
fn a_label_of_a_record_type_enters_the_key_and_the_likeness() {
    let (_, mut names) = tiny();
    let t = names.name(&nm("x"), Span::new(0, 1)).expect("a name");
    let labels = [
        Var::named(&mut names, &nm("x"), Span::new(0, 1)).expect("a name"),
        Var::named(&mut names, &nm("y"), Span::new(2, 3)).expect("a name"),
    ];
    let at = Span::new(0, 5);
    let mut b = Builder::alone(antt_terms::StackBudget::UNLIMITED);
    let mut built = |label: Var<'static>, record: bool| {
        let mut g = b.group(&[], &[]);
        let (first, second) = (g.interval(at), g.local(label, at));
        let ty = match record {
            true => {
                let last = Var::named(&mut names, &nm("z"), Span::new(4, 5)).expect("a name");
                g.record_type(vec![(label, first), (last, second)], at)
            }
            false => {
                let kind = ast::BinderKind::Explicit;
                let (name, ty, marker) = (label, first, at);
                let last = Bind::Domain {
                    kind,
                    ty: second,
                    marker,
                };
                g.times(vec![Bind::Named { name, kind, ty }, last], at)
            }
        };
        g.clause(Lhs::Alias, ty, Vec::new(), at);
        let ty = g.interval(at);
        g.function(t, ty).expect("closes")
    };
    let records = labels.map(|label| built(label, true));
    let products = labels.map(|label| built(label, false));
    let name_of = |_: ast::GlobalId| -> std::sync::Arc<str> { "".into() };
    let unlimited = antt_terms::StackBudget::UNLIMITED;
    let key = |g: &Built<'static>| {
        (GroupKey::begin(names.toks(), &name_of, b"", unlimited).finish(g.scoped())).0
    };
    let likeness = |g: &Built<'static>| {
        GroupKey::likeness(names.toks(), &name_of, g.scoped(), unlimited)
            .expect("a likeness")
            .0
    };
    assert_ne!(key(&records[0]), key(&records[1]));
    assert_ne!(likeness(&records[0]), likeness(&records[1]));
    assert_ne!(key(&products[0]), key(&products[1]));
    assert_eq!(likeness(&products[0]), likeness(&products[1]));
}

/// The labels of a record's pattern say which field each part is. So two groups that differ in a pattern's label alone have two keys and two likenesses.
#[test]
fn a_label_of_a_records_pattern_enters_the_key_and_the_likeness() {
    // (the names are the tokens of a text that antt's lexer read, as the scope checker's are)
    let src = "t x y z";
    let toks = crate::token::lex(src).expect("lexes");
    let names: NameTable<'_, 'static> = NameTable::from_toks(crate::scope::Toks::new(src, &toks));
    let [t, x, y, z] = [0, 1, 2, 3].map(|tok| names.of_token(TokIx(tok)));
    let (labels, bound) = ([x, y], Var::of(&names, z));
    let at = Span::new(0, 7);
    let mut b = Builder::alone(antt_terms::StackBudget::UNLIMITED);
    let mut built = |label: NameRef<'static>, nested: bool, in_a_let: bool| {
        let mut g = b.group(&[], &[]);
        // (both: on the left of the clause)
        if nested && in_a_let {
            let whole = g.pat_record(vec![(label, Pat::var(bound))].into(), at);
            let (pats, head_parts) = (vec![ArgPat::explicit(whole)], vec![at]);
            let (body, ty) = (g.local(bound, at), g.interval(at));
            g.clause(Lhs::Patterns { pats, head_parts }, body, Vec::new(), at);
            return g.function(t, ty).expect("closes");
        }
        let mut fields = vec![(label, TuplePattern::name(bound))];
        if nested {
            fields = vec![(labels[0], g.tuple_record(fields.into(), at))];
        }
        let body = g.local(bound, at);
        let term = match in_a_let {
            true => {
                let (pat, ty, value) = (LetBind::Record(fields.into()), None, g.interval(at));
                g.let_(
                    Let {
                        pat,
                        ty,
                        value,
                        body,
                    },
                    at,
                )
            }
            false => g.lam(vec![LamBind::Record(fields.into())], body, at),
        };
        g.clause(Lhs::Alias, term, Vec::new(), at);
        let ty = g.interval(at);
        g.function(t, ty).expect("closes")
    };
    let name_of = |_: ast::GlobalId| -> std::sync::Arc<str> { "".into() };
    let unlimited = antt_terms::StackBudget::UNLIMITED;
    for (nested, in_a_let) in [(false, false), (true, false), (false, true), (true, true)] {
        let [one, other] = labels.map(|label| built(label, nested, in_a_let));
        let key = |g: &Built<'static>| {
            (GroupKey::begin(names.toks(), &name_of, b"", unlimited).finish(g.scoped())).0
        };
        let likeness = |g: &Built<'static>| {
            (GroupKey::likeness(names.toks(), &name_of, g.scoped(), unlimited).expect("a likeness"))
                .0
        };
        assert_ne!(key(&one), key(&other), "{nested} {in_a_let}");
        assert_ne!(likeness(&one), likeness(&other), "{nested} {in_a_let}");
    }
}

/// The type of an annotated pattern after a λ is held to the function's domain. So two groups that differ in that type alone, or in whether
/// it is written at all, have two keys and two likenesses.
#[test]
fn the_type_of_an_annotated_pattern_enters_the_key_and_the_likeness() {
    let src = "t x y";
    let toks = crate::token::lex(src).expect("lexes");
    let names: NameTable<'_, 'static> = NameTable::from_toks(crate::scope::Toks::new(src, &toks));
    let [t, x, y] = [0, 1, 2].map(|tok| names.of_token(TokIx(tok)));
    let (x, y) = (Var::of(&names, x), Var::of(&names, y));
    let at = Span::new(0, 5);
    let mut b = Builder::alone(antt_terms::StackBudget::UNLIMITED);
    let mut built = |which: u8| {
        let mut g = b.group(&[], &[]);
        let parts = vec![TuplePattern::name(x), TuplePattern::name(y)];
        let binder = match which {
            0 => LamBind::Tuple(parts),
            1 => LamBind::AnnotatedTuple(parts, g.interval(at)),
            _ => LamBind::AnnotatedTuple(parts, g.cofibrations(at)),
        };
        let body = g.local(x, at);
        let term = g.lam(vec![binder], body, at);
        g.clause(Lhs::Alias, term, Vec::new(), at);
        let ty = g.interval(at);
        g.function(t, ty).expect("closes")
    };
    let name_of = |_: ast::GlobalId| -> std::sync::Arc<str> { "".into() };
    let unlimited = antt_terms::StackBudget::UNLIMITED;
    let all = [0, 1, 2].map(&mut built);
    let key = |g: &Built<'static>| {
        (GroupKey::begin(names.toks(), &name_of, b"", unlimited).finish(g.scoped())).0
    };
    let likeness = |g: &Built<'static>| {
        (GroupKey::likeness(names.toks(), &name_of, g.scoped(), unlimited).expect("a likeness")).0
    };
    for (i, j) in [(0, 1), (0, 2), (1, 2)] {
        assert_ne!(key(&all[i]), key(&all[j]), "{i} {j}");
        assert_ne!(likeness(&all[i]), likeness(&all[j]), "{i} {j}");
    }
}

/// So do the labels of an annotated record's pattern, and whether it is a record's or a tuple's. Five binders with one type: two records that differ in a label alone,
/// a record of two fields, a tuple with the same two parts, and a record with no field. No two have one key or one likeness.
#[test]
fn the_labels_of_an_annotated_pattern_enter_the_key_and_the_likeness() {
    let src = "t x y z w";
    let toks = crate::token::lex(src).expect("lexes");
    let names: NameTable<'_, 'static> = NameTable::from_toks(crate::scope::Toks::new(src, &toks));
    let [t, x, y, z, w] = [0, 1, 2, 3, 4].map(|tok| names.of_token(TokIx(tok)));
    let (labels, bound, other) = ([x, y], Var::of(&names, z), Var::of(&names, w));
    let at = Span::new(0, 9);
    let mut b = Builder::alone(antt_terms::StackBudget::UNLIMITED);
    let mut built = |which: u8| {
        let mut g = b.group(&[], &[]);
        let ty = g.interval(at);
        let binder = match which {
            0 => LamBind::AnnotatedRecord(vec![(labels[0], TuplePattern::name(bound))].into(), ty),
            1 => LamBind::AnnotatedRecord(vec![(labels[1], TuplePattern::name(bound))].into(), ty),
            2 => {
                let parts = [bound, other].map(TuplePattern::name);
                LamBind::AnnotatedRecord(Vec::from_iter(labels.into_iter().zip(parts)).into(), ty)
            }
            3 => LamBind::AnnotatedTuple([bound, other].map(TuplePattern::name).into(), ty),
            _ => LamBind::AnnotatedRecord(vec![].into(), ty),
        };
        let body = g.interval(at);
        let term = g.lam(vec![binder], body, at);
        g.clause(Lhs::Alias, term, Vec::new(), at);
        let ty = g.interval(at);
        g.function(t, ty).expect("closes")
    };
    let name_of = |_: ast::GlobalId| -> std::sync::Arc<str> { "".into() };
    let unlimited = antt_terms::StackBudget::UNLIMITED;
    let all = [0, 1, 2, 3, 4].map(&mut built);
    let key = |g: &Built<'static>| {
        (GroupKey::begin(names.toks(), &name_of, b"", unlimited).finish(g.scoped())).0
    };
    let likeness = |g: &Built<'static>| {
        (GroupKey::likeness(names.toks(), &name_of, g.scoped(), unlimited).expect("a likeness")).0
    };
    for i in 0..5 {
        for j in 0..i {
            assert_ne!(key(&all[i]), key(&all[j]), "{i} {j}");
            assert_ne!(likeness(&all[i]), likeness(&all[j]), "{i} {j}");
        }
    }
}

/// Nesting past what the checking thread's stack can follow is refused where the node is made,
/// and what stays within it is not: a front end has descended nothing, and the walkers over a
/// scoped tree do not probe.
#[test]
fn nesting_deeper_than_the_stack_allows_is_refused() {
    let (_, mut names) = tiny();
    let x = names.name(&nm("x"), Span::new(0, 1)).expect("a name");
    let at = Span::new(0, 1);
    antt_terms::with_large_stack(move |stack| {
        let limit = (stack.bytes() - antt_terms::StackBudget::MARGIN) / build::DEPTH_BYTES;
        let mut b = Builder::alone(stack);
        for (extra, refused) in [(0usize, false), (1, true)] {
            let mut g = b.group(&[], &[]);
            let mut t = g.interval(at);
            // (a leaf is at depth 1: `limit + extra` levels in all)
            for _ in 1..limit + extra {
                t = g.in_s(t, at);
            }
            g.clause(Lhs::Alias, t, Vec::new(), at);
            let ty = g.interval(at);
            match g.function(x, ty) {
                Ok(_) => assert!(!refused, "{} levels were let through", limit + extra),
                Err(m) => {
                    assert!(refused, "{m}");
                    assert!(matches!(m.kind, MisuseKind::TooDeep { .. }), "{m}");
                    assert!(m.to_string().contains("nested deeper"), "{m}");
                }
            }
        }
    });
}

/// What a front end holds outside a group's arena is freed in constant stack: a pattern, a tuple pattern,
/// a level, a cofibration and `where` blocks in one another, each nested far deeper than the thread
/// has frames for, and a closed group that holds such a pattern. (The drop that the compiler writes
/// for any of the five overflows this thread, which ends the test run.)
#[test]
fn what_nests_deep_is_freed_on_a_small_stack() {
    const DEEP: usize = 200_000;
    let on_a_small_stack = std::thread::Builder::new().stack_size(256 << 10);
    let freed = on_a_small_stack.spawn(|| {
        let (_, mut names) = tiny();
        let x = Var::named(&mut names, &nm("x"), Span::new(0, 1)).expect("a name");
        let y = Var::named(&mut names, &nm("y"), Span::new(2, 3)).expect("a name");
        let z = names.name(&nm("z"), Span::new(4, 5)).expect("a name");
        let at = Span::new(0, 5);
        let mut b = Builder::alone(antt_terms::StackBudget::UNLIMITED);
        let mut g = b.group(&[], &[]);
        let deep_pattern = |g: &mut Group<'static>, x: Var<'static>| {
            let mut p = Pat::var(x);
            for k in 0..DEEP {
                p = match k % 2 {
                    0 => g.pat_con(PatHead::Con(Vec::new()), vec![ArgPat::explicit(p)], at),
                    _ => {
                        let beside = g.pat_con(PatHead::Con(Vec::new()), Vec::new(), at);
                        g.pat_tuple(vec![p, beside], at)
                    }
                };
            }
            p
        };
        drop(deep_pattern(&mut g, x));
        let mut t = TuplePattern::name(x);
        let mut l = build::Level::num(0);
        let mut c = build::Cof::eq(build::Dim::ZERO, build::Dim::ONE);
        for k in 0..DEEP {
            let beside = g.tuple_record(Vec::new().into(), at);
            t = g.tuple_tuple(vec![t, beside], at);
            l = match k % 3 {
                0 => g.level_max(build::Level::num(0), l, at),
                1 => g.level_max(l, build::Level::num(0), at),
                _ => g.level_plus(l, 1, at),
            };
            c = match k % 3 {
                0 => g.cof_and(c, build::Cof::eq(build::Dim::ZERO, build::Dim::ONE), at),
                1 => g.cof_or(build::Cof::eq(build::Dim::ZERO, build::Dim::ONE), c, at),
                _ => g.cof_forall(x, c, at),
            };
        }
        drop((t, l, c));
        let mut inner: Vec<build::WhereFunction<'static>> = Vec::new();
        for _ in 0..DEEP / 10 {
            let mut w = b.group(&[], &[]);
            let body = w.interval(at);
            w.clause(Lhs::Alias, body, std::mem::take(&mut inner), at);
            let ty = w.interval(at);
            inner.push(w.where_function(z, ty).expect("no misuse"));
        }
        drop(inner);
        drop(wheres(DEEP / 10, TmRef(0)));
        let pats = vec![ArgPat::explicit(deep_pattern(&mut g, y))];
        let body = g.interval(at);
        let head_parts = vec![at];
        g.clause(Lhs::Patterns { pats, head_parts }, body, Vec::new(), at);
        let ty = g.interval(at);
        // (no former met a misuse, so each gave what it was asked for and no placeholder)
        drop(g.function(z, ty).expect("no misuse"));
    });
    freed.expect("a thread").join().expect("no panic");
}

/// A group with an empty arena.
fn scoped(kind: ScopedKind) -> Scoped {
    Scoped {
        ast: Ast::default(),
        kind,
        private: false,
        sealing: crate::scope::Sealing::default(),
        levels: Vec::new(),
        modules: Vec::new(),
        fixities: Vec::new(),
        opened: Vec::new(),
    }
}

/// A clause `f = body` under `deep` levels, each a `where` block that holds a `mutual` block that holds a function.
/// (No builder puts a `mutual` block in a `where` block: put together by hand.)
fn wheres(deep: usize, body: TmRef) -> Clause {
    let clause = |body, where_| Clause {
        span: Span::new(0, 5),
        lhs: ClauseLhs::Alias,
        body,
        where_,
    };
    (0..deep).fold(clause(body, Vec::new()), |inner, _| {
        let f = scoped(ScopedKind::Function {
            name: TokIx(0),
            ty: TmRef(0),
            clauses: vec![inner],
        });
        clause(TmRef(0), vec![scoped(ScopedKind::Mutual(vec![f]))])
    })
}

type Trees = (ast::Pat, ast::TuplePat, ast::Level, ast::Cof);

/// A pattern, a tuple pattern, a level and a cofibration `deep` levels deep, every variant among
/// them, each level now in a first place of the next, now in a last.
fn trees(deep: usize) -> Trees {
    let at = ast::BinderId::at(Span::new(0, 5));
    let p = ast::Pat::Hyp(TokIx(0), TokIx(1));
    let t = ast::TuplePat::Name(TokIx(0));
    trees_over((p, t, ast::Level::Param(1), ast::Cof::Var(at)), deep)
}

/// [`trees`] with these four at the bottom.
fn trees_over((mut p, mut t, mut l, mut c): Trees, deep: usize) -> Trees {
    use ast::{ArgPat, Cof, Dim, Level, Pat, TuplePat};
    let (at, tok) = (Span::new(0, 5), TokIx);
    let leaf = || Box::new(Cof::Eq(Dim::Zero, Dim::One));
    for k in 0..deep {
        p = match k % 3 {
            0 => Pat::Tuple(vec![p, Pat::Var(tok(2))]),
            1 => Pat::Tuple(vec![Pat::Anon(tok(3)), p]),
            _ => Pat::Con {
                con: ast::PatHead::Sibling(tok(4)),
                span: at,
                pats: vec![
                    ArgPat::Named(braces(tok(5)), p),
                    ArgPat::Explicit(Pat::Var(tok(6))),
                ],
            },
        };
        t = match k % 2 {
            0 => TuplePat::Tuple(vec![t, TuplePat::Anon(tok(1))]),
            _ => TuplePat::Tuple(vec![TuplePat::Name(tok(2)), t]),
        };
        l = match k % 3 {
            0 => Level::Max(Box::new(Level::Num(7)), Box::new(l)),
            1 => Level::Max(Box::new(l), Box::new(Level::Num(8))),
            _ => Level::Plus(Box::new(l), 9),
        };
        c = match k % 4 {
            0 => Cof::And(Box::new(c), leaf()),
            1 => Cof::Or(leaf(), Box::new(c)),
            2 => Cof::And(leaf(), Box::new(c)),
            _ => Cof::Forall(tok(1), Box::new(c)),
        };
    }
    (p, t, l, c)
}

/// The four are copied by loops: a copy is equal to what it was made from.
#[test]
fn a_copy_of_what_nests_is_equal_to_it() {
    for deep in [0, 1, 2, 3, 4, 5, 40] {
        let made = trees(deep);
        assert_eq!(made.clone(), made, "{deep}");
    }
    let con = ast::PatHead::Con(Vec::new());
    let (span, pats) = (Span::new(0, 5), Vec::new());
    let empty = vec![
        ast::Pat::Tuple(Vec::new()),
        ast::Pat::Con { con, span, pats },
    ];
    let made = (
        ast::Pat::Tuple(empty),
        ast::TuplePat::Tuple(vec![ast::TuplePat::Tuple(Vec::new())]),
    );
    assert_eq!(made.clone(), made);
}

/// A copy of each, 200,000 deep, is made on a 256 KiB thread. (The derived `Clone` of any of the
/// four overflows this thread, which aborts the test run.)
#[test]
fn what_nests_deep_is_copied_on_a_small_stack() {
    let on_a_small_stack = std::thread::Builder::new().stack_size(256 << 10);
    let copied = on_a_small_stack.spawn(|| drop(trees(200_000).clone()));
    copied.expect("a thread").join().expect("no panic");
}

/// Groups in one another, `deep` levels deep, put together by hand (no builder puts a `mutual` block in
/// a `where` block): functions with several clauses and `mutual` blocks, the deep group now first among
/// its neighbors, now last, now between two.
fn groups(deep: usize) -> Scoped {
    // (every field is filled and changes from level to level, so that a copy which drops one differs)
    let scoped = |k: usize, kind: ScopedKind| {
        let mut ast = Ast::default();
        let projected = Tm::ProjN(TmRef(0), k as u32, crate::ast::Label::default());
        ast.push(Span::new(k, k + 1), projected);
        let (assoc, level) = (crate::cst::Assoc::Left, k as u32);
        Scoped {
            ast,
            kind,
            private: k.is_multiple_of(2),
            sealing: crate::scope::Sealing {
                opaque: k.is_multiple_of(3),
                unfoldable: k.is_multiple_of(5),
                unfolding: vec![(Span::new(k, k + 1), ast::GlobalId(k as u32))],
                axiom: k.is_multiple_of(7),
                no_help: k.is_multiple_of(2),
                pattern: false,
                instance: false,
                bundle: false,
            },
            levels: vec![TokIx(k as u32)],
            modules: vec![(crate::scope::ModuleId(k as u32), Vec::new(), k as u32)],
            fixities: vec![(TokIx(k as u32), ast::Fixity { assoc, level })],
            opened: vec![crate::scope::OpenedHere {
                name: k.to_string(),
                head: crate::scope::OpenedFrom::Parameter(k as u32),
                labels: vec![k.to_string()],
                field: Some(ast::GlobalId(k as u32)),
                operator: k.is_multiple_of(2),
                fixity: None,
                through: None,
                bound_in_the_group: false,
                lent: false,
                under: 0,
            }],
        }
    };
    let leaf = |k: usize| {
        let (name, list) = (TokIx(k as u32), TmRef(0));
        scoped(k, ScopedKind::Ruleset { name, list })
    };
    let clause = |k: usize, where_: Vec<Scoped>| crate::scope::Clause {
        span: Span::new(k, k + 5),
        lhs: match k % 2 {
            0 => ClauseLhs::Alias,
            _ => ClauseLhs::Patterns {
                pats: Vec::new(),
                head_parts: vec![Span::new(k, k + 1)],
            },
        },
        body: TmRef(k as u32),
        where_,
    };
    let mut g = leaf(0);
    for k in 1..=deep {
        let clauses = match k % 3 {
            0 => {
                g = scoped(k, ScopedKind::Mutual(vec![leaf(k), g, leaf(k + 1)]));
                continue;
            }
            1 => vec![clause(k, vec![g, leaf(k)]), clause(k + 1, Vec::new())],
            _ => vec![
                clause(k, Vec::new()),
                clause(k + 1, vec![leaf(k)]),
                clause(k + 2, vec![leaf(k + 1), g]),
            ],
        };
        let (name, ty) = (TokIx(k as u32), TmRef(k as u32));
        g = scoped(k, ScopedKind::Function { name, ty, clauses });
    }
    g
}

/// A group is copied by a loop too: a copy is equal to what it was made from.
#[test]
fn a_copy_of_groups_in_one_another_is_equal_to_them() {
    for deep in [0, 1, 2, 3, 4, 5, 6, 40] {
        let made = groups(deep);
        assert_eq!(made.clone(), made, "{deep}");
    }
}

/// A copy of groups 20,000 deep is made on a 256 KiB thread. (The derived `Clone` overflows this
/// thread, which aborts the test run.)
#[test]
fn groups_in_one_another_are_copied_on_a_small_stack() {
    let on_a_small_stack = std::thread::Builder::new().stack_size(256 << 10);
    let copied = on_a_small_stack.spawn(|| drop(groups(20_000).clone()));
    copied.expect("a thread").join().expect("no panic");
}

/// Each of `all` is equal to its own copy and to the copy of no other.
fn each_differs<T: Clone + PartialEq + std::fmt::Debug>(all: &[T]) {
    for (i, a) in all.iter().enumerate() {
        for (j, b) in all.iter().enumerate() {
            assert_eq!(*a == b.clone(), i == j, "{a:?} and {b:?}");
        }
    }
}

/// The four are compared by loops: two that differ in a variant, a field or a length are not equal.
#[test]
fn what_nests_differs_from_what_differs_from_it_in_one_place() {
    use ast::{ArgPat, Cof, Dim, Level, Pat, PatHead, TuplePat};
    let (tok, at) = (TokIx, Span::new(0, 5));
    let num = |n| Box::new(Level::Num(n));
    each_differs(&[
        Level::Num(0),
        Level::Num(1),
        Level::Param(0),
        Level::Param(1),
        Level::Plus(num(0), 1),
        Level::Plus(num(0), 2),
        Level::Plus(num(1), 1),
        Level::Max(num(0), num(0)),
        Level::Max(num(0), num(1)),
        Level::Max(num(1), num(0)),
    ]);
    let var = |k| Box::new(Cof::Var(ast::BinderId::at(Span::new(k, k + 1))));
    each_differs(&[
        Cof::Eq(Dim::Zero, Dim::Zero),
        Cof::Eq(Dim::Zero, Dim::One),
        Cof::Eq(Dim::One, Dim::Zero),
        *var(0),
        *var(1),
        Cof::And(var(0), var(0)),
        Cof::And(var(0), var(1)),
        Cof::And(var(1), var(0)),
        Cof::Or(var(0), var(0)),
        Cof::Or(var(0), var(1)),
        Cof::Or(var(1), var(0)),
        Cof::Forall(tok(0), var(0)),
        Cof::Forall(tok(0), var(1)),
        Cof::Forall(tok(1), var(0)),
    ]);
    let name = |k| TuplePat::Name(tok(k));
    each_differs(&[
        name(0),
        name(1),
        TuplePat::Anon(tok(0)),
        TuplePat::Anon(tok(1)),
        TuplePat::Tuple(vec![]),
        TuplePat::Tuple(vec![name(0)]),
        TuplePat::Tuple(vec![name(1)]),
        TuplePat::Tuple(vec![name(0), name(0)]),
        TuplePat::Tuple(vec![TuplePat::Tuple(vec![])]),
    ]);
    let x = |k| Pat::Var(tok(k));
    let con = |con, span, pats| Pat::Con { con, span, pats };
    let c0 = |pats| con(PatHead::Sibling(tok(0)), at, pats);
    each_differs(&[
        x(0),
        x(1),
        Pat::Anon(tok(0)),
        Pat::Anon(tok(1)),
        Pat::Hyp(tok(0), tok(0)),
        Pat::Hyp(tok(0), tok(1)),
        Pat::Hyp(tok(1), tok(0)),
        Pat::Tuple(vec![]),
        Pat::Tuple(vec![x(0)]),
        Pat::Tuple(vec![x(1)]),
        Pat::Tuple(vec![x(0), x(0)]),
        c0(vec![]),
        con(PatHead::Sibling(tok(1)), at, vec![]),
        con(PatHead::Con(vec![]), at, vec![]),
        con(PatHead::Sibling(tok(0)), Span::new(0, 4), vec![]),
        c0(vec![ArgPat::Explicit(x(0))]),
        c0(vec![ArgPat::Explicit(x(1))]),
        c0(vec![ArgPat::Named(braces(tok(0)), x(0))]),
        c0(vec![ArgPat::Named(braces(tok(0)), x(1))]),
        c0(vec![ArgPat::Named(braces(tok(1)), x(0))]),
        c0(vec![ArgPat::Named(
            ast::ArgLabel {
                tok: tok(0),
                instance: true,
            },
            x(0),
        )]),
        c0(vec![ArgPat::Explicit(x(0)), ArgPat::Explicit(x(0))]),
    ]);
}

fn data(name: TokIx) -> DataDecl {
    DataDecl {
        name,
        params: Vec::new(),
        ty: TmRef(0),
        cons: Vec::new(),
    }
}

fn record(name: TokIx) -> RecordDecl {
    RecordDecl {
        name,
        params: Vec::new(),
        ty: TmRef(0),
        fields: Vec::new(),
        field_fixities: Vec::new(),
        field_public: Vec::new(),
        field_opened: Vec::new(),
        field_binders: Vec::new(),
    }
}

/// So are a group, its kind and a clause.
#[test]
fn a_group_differs_from_what_differs_from_it_in_one_place() {
    let (tok, at) = (TokIx, Span::new(0, 5));
    let ruleset = |name, list| ScopedKind::Ruleset { name, list };
    let group = |k| scoped(ruleset(tok(k), TmRef(0)));
    let clause = |span, lhs, body, where_| Clause {
        span,
        lhs,
        body,
        where_,
    };
    let alias = |where_| clause(at, ClauseLhs::Alias, TmRef(0), where_);
    let function = |name, ty, clauses| ScopedKind::Function { name, ty, clauses };
    let named = |(field, name)| crate::scope::OpenedName {
        under: [].into(),
        field: tok(field),
        name: tok(name),
        ahead: None,
    };
    let opening = |record, openee, names: &[(u32, u32)], defines| ScopedKind::Open {
        record: Some(ast::GlobalId(record)),
        openee: TmRef(openee),
        names: names.iter().copied().map(named).collect(),
        defines,
    };
    let open = |record, openee, name| opening(record, openee, &[(name, name)], None);
    each_differs(&[
        function(tok(0), TmRef(0), vec![]),
        function(tok(1), TmRef(0), vec![]),
        function(tok(0), TmRef(1), vec![]),
        function(tok(0), TmRef(0), vec![alias(vec![])]),
        function(tok(0), TmRef(0), vec![alias(vec![group(0)])]),
        function(tok(0), TmRef(0), vec![alias(vec![]), alias(vec![])]),
        ScopedKind::Data(data(tok(0))),
        ScopedKind::Data(data(tok(1))),
        ScopedKind::Record(record(tok(0))),
        ScopedKind::Record(record(tok(1))),
        ScopedKind::Mutual(vec![]),
        ScopedKind::Mutual(vec![group(0)]),
        ScopedKind::Mutual(vec![group(1)]),
        ScopedKind::Mutual(vec![group(0), group(0)]),
        open(0, 0, 0),
        open(1, 0, 0),
        open(0, 1, 0),
        open(0, 0, 1),
        opening(0, 0, &[(1, 0)], None),
        opening(0, 0, &[(0, 0), (1, 1)], None),
        opening(0, 0, &[(0, 0)], Some(tok(0))),
        opening(0, 0, &[(0, 0)], Some(tok(1))),
        ruleset(tok(0), TmRef(0)),
        ruleset(tok(1), TmRef(0)),
        ruleset(tok(0), TmRef(1)),
    ]);
    let patterns = ClauseLhs::Patterns {
        pats: Vec::new(),
        head_parts: Vec::new(),
    };
    each_differs(&[
        alias(vec![]),
        clause(Span::new(0, 4), ClauseLhs::Alias, TmRef(0), vec![]),
        clause(at, patterns, TmRef(0), vec![]),
        clause(at, ClauseLhs::Alias, TmRef(1), vec![]),
        alias(vec![group(0)]),
        alias(vec![group(1)]),
        alias(vec![group(0), group(0)]),
    ]);
    let mut ast = Ast::default();
    ast.push(at, Tm::I);
    let (assoc, level) = (crate::cst::Assoc::Non, 0);
    each_differs(&[
        group(0),
        group(1),
        Scoped { ast, ..group(0) },
        Scoped {
            private: true,
            ..group(0)
        },
        Scoped {
            sealing: crate::scope::Sealing {
                opaque: true,
                unfoldable: false,
                unfolding: Vec::new(),
                axiom: false,
                pattern: false,
                instance: false,
                bundle: false,
                no_help: false,
            },
            ..group(0)
        },
        Scoped {
            levels: vec![tok(0)],
            ..group(0)
        },
        Scoped {
            modules: vec![(ModuleId(0), Vec::new(), 0)],
            ..group(0)
        },
        Scoped {
            fixities: vec![(tok(0), ast::Fixity { assoc, level })],
            ..group(0)
        },
    ]);
}

/// The loops print what the derived `Debug` prints for `{:?}`, and `{:#?}` prints the same one line.
#[test]
fn what_nests_is_printed_as_the_derived_debug_prints_it() {
    use ast::{ArgPat, Cof, Dim, Level, Pat, PatHead, TuplePat};
    let (tok, at) = (TokIx, Span::new(0, 5));
    let l = Level::Max(
        Box::new(Level::Plus(Box::new(Level::Param(1)), 9)),
        Box::new(Level::Num(7)),
    );
    assert_eq!(format!("{l:?}"), "Max(Plus(Param(1), 9), Num(7))");
    let x = ast::BinderId::at(at);
    let c = Cof::And(
        Box::new(Cof::Or(
            Box::new(Cof::Eq(Dim::Zero, Dim::One)),
            Box::new(Cof::Var(x)),
        )),
        Box::new(Cof::Forall(
            tok(1),
            Box::new(Cof::Eq(Dim::One, Dim::Var(x))),
        )),
    );
    assert_eq!(
        format!("{c:?}"),
        format!("And(Or(Eq(Zero, One), Var({x:?})), Forall(TokIx(1), Eq(One, Var({x:?}))))")
    );
    let t = TuplePat::Tuple(vec![
        TuplePat::Name(tok(0)),
        TuplePat::Tuple(Vec::new()),
        TuplePat::Anon(tok(1)),
    ]);
    assert_eq!(
        format!("{t:?}"),
        "Tuple([Name(TokIx(0)), Tuple([]), Anon(TokIx(1))])"
    );
    let p = Pat::Con {
        con: PatHead::Sibling(tok(4)),
        span: at,
        pats: vec![
            ArgPat::Named(
                braces(tok(5)),
                Pat::Tuple(vec![Pat::Var(tok(2)), Pat::Anon(tok(3))]),
            ),
            ArgPat::Explicit(Pat::Hyp(tok(0), tok(1))),
        ],
    };
    assert_eq!(
        format!("{p:?}"),
        format!(
            "Con {{ con: Sibling(TokIx(4)), span: {at:?}, pats: [Named(ArgLabel {{ tok: TokIx(5), instance: false }}, Tuple([Var(TokIx(2)), \
             Anon(TokIx(3))])), Explicit(Hyp(TokIx(0), TokIx(1)))] }}"
        )
    );
    assert_eq!(format!("{p:#?}"), format!("{p:?}"));

    let group = |kind: &str| {
        let (ast, sealing) = (Ast::default(), crate::scope::Sealing::default());
        format!(
            "Scoped {{ ast: {ast:?}, kind: {kind}, private: false, sealing: {sealing:?}, levels: [], \
             modules: [], fixities: [], opened: [] }}"
        )
    };
    let inner = scoped(ScopedKind::Ruleset {
        name: tok(1),
        list: TmRef(2),
    });
    let inner_text = group("Ruleset { name: TokIx(1), list: TmRef(2) }");
    assert_eq!(format!("{inner:?}"), inner_text);
    let clause = Clause {
        span: at,
        lhs: ClauseLhs::Alias,
        body: TmRef(3),
        where_: vec![inner.clone(), inner],
    };
    let clause_text = format!(
        "Clause {{ span: {at:?}, lhs: Alias, body: TmRef(3), where_: [{inner_text}, {inner_text}] }}"
    );
    assert_eq!(format!("{clause:?}"), clause_text);
    let function = ScopedKind::Function {
        name: tok(0),
        ty: TmRef(1),
        clauses: vec![clause],
