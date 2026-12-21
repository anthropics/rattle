// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Terms: Agda reflected syntax to antt expressions.

use super::Emitter;
use super::cubical::{I0, I1, IMAX, IMIN, INEG, vis};
use super::cx::{Cx, LocalKind};
use super::sig::{INTERVAL, ISONE, LEVEL, Slot, imp_name, is_def};
use crate::antt::{Dim, EArg, Ex, LamB, Lvl, PiB};
use crate::syntax::{Arg, Defn, Literal, QName, Sort, Term, Visibility, db};
use std::collections::BTreeMap;
use std::rc::Rc;

pub const PATHP: &str = "Agda.Primitive.Cubical.PathP";
pub const PATH_EQ: &str = "Agda.Builtin.Cubical.Path._≡_";
pub const CORE_PATH: &str = "Cubical.Core.Primitives.Path";
pub const CORE_PATHP: &str = "Cubical.Core.Primitives._[_≡_]";
pub const SUB: &str = "Agda.Builtin.Cubical.Sub.Sub";
pub const CORE_SUB: &str = "Cubical.Core.Primitives._[_↦_]";
pub const INS: &str = "Agda.Builtin.Cubical.Sub.inS";
pub const OUTS: &str = "Agda.Builtin.Cubical.Sub.primSubOut";
pub const PARTIAL: &str = "Agda.Primitive.Cubical.Partial";
pub const PARTIALP: &str = "Agda.Primitive.Cubical.PartialP";
pub const HCOMP: &str = "Agda.Primitive.Cubical.primHComp";
pub const COMP: &str = "Agda.Primitive.Cubical.primComp";
pub const TRANSP: &str = "Agda.Primitive.Cubical.primTransp";
pub const HFILL: &str = "Cubical.Core.Primitives.hfill";
pub const FILL: &str = "Cubical.Core.Primitives.fill";
pub const HFILL2: &str = "Agda.Builtin.Cubical.HCompU.Helpers.hfill";
pub const FILL2: &str = "Agda.Builtin.Cubical.HCompU.Helpers.fill";
pub const SIGMA_SYNTAX: &str = "Cubical.Core.Primitives.Σ-syntax";
pub const LZERO: &str = "Agda.Primitive.lzero";
pub const LSUC: &str = "Agda.Primitive.lsuc";
pub const LMAX: &str = "Agda.Primitive._⊔_";
pub const ITISONE: &str = "Agda.Primitive.Cubical.itIsOne";
pub const ISONE1: &str = "Agda.Primitive.Cubical.IsOne1";
pub const ISONE2: &str = "Agda.Primitive.Cubical.IsOne2";
pub const GLUE: &str = "Cubical.Core.Glue.Glue";
pub const UNGLUE: &str = "Cubical.Core.Glue.unglue";
pub const PRIM_GLUE: &str = "Agda.Builtin.Cubical.Glue.primGlue";
pub const PRIM_GLUE_IN: &str = "Agda.Builtin.Cubical.Glue.prim^glue";
pub const PRIM_UNGLUE: &str = "Agda.Builtin.Cubical.Glue.prim^unglue";
pub const UNIT: &str = "Agda.Builtin.Unit.⊤";
pub const TT: &str = "Agda.Builtin.Unit.tt";

/// Names handled by the emitter itself: never emitted as declarations, never imported.
pub const BUILTINS: &[&str] = &[
    PATHP,
    PATH_EQ,
    CORE_PATH,
    CORE_PATHP,
    SUB,
    CORE_SUB,
    INS,
    OUTS,
    PARTIAL,
    PARTIALP,
    HCOMP,
    COMP,
    TRANSP,
    HFILL,
    FILL,
    HFILL2,
    FILL2,
    super::SIGMA,
    SIGMA_SYNTAX,
    "Agda.Builtin.Sigma._,_",
    "Agda.Builtin.Sigma.Σ.fst",
    "Agda.Builtin.Sigma.Σ.snd",
    LZERO,
    LSUC,
    LMAX,
    LEVEL,
    ITISONE,
    ISONE1,
    ISONE2,
    ISONE,
    INTERVAL,
    I0,
    I1,
    IMIN,
    IMAX,
    INEG,
    super::cubical::POR,
    super::cubical::EMPTY,
    UNIT,
    TT,
    "Agda.Primitive.Cubical.IUniv",
    "Agda.Primitive.SSet",
    "Agda.Primitive.Set",
    "Agda.Primitive.Setω",
    "Agda.Primitive.LevelUniv",
];

pub fn is_builtin(q: &QName) -> bool {
    BUILTINS.contains(&&*q.text) && q.genuine()
}

/// Clears Emitter::expected for the duration of a scope and restores it on drop (the stated
/// type belongs to the term at hand, never to its subterms).
struct ExpectGuard<'e> {
    cell: &'e std::cell::RefCell<Option<(Rc<Term>, usize)>>,
    saved: Option<(Rc<Term>, usize)>,
}

impl<'e> ExpectGuard<'e> {
    fn clear(cell: &'e std::cell::RefCell<Option<(Rc<Term>, usize)>>) -> ExpectGuard<'e> {
        let saved = cell.borrow_mut().take();
        ExpectGuard { cell, saved }
    }
}

impl Drop for ExpectGuard<'_> {
    fn drop(&mut self) {
        *self.cell.borrow_mut() = self.saved.take();
    }
}

impl Emitter<'_> {
    /// Is 'g gargs' — g the copattern definition currently emitted as a record literal over
    /// where-bound fields (Emitter::self_record) — applied to exactly its own left-hand side, so
    /// that a projection of it is a field being defined rather than a recursive reference? The
    /// visible arguments are compared with the left-hand side's printed patterns as printed
    /// text (both sides render in the clause's context, so a variable prints alike), up to one
    /// layer of parentheses (a tuple pattern prints '(a , b)', the argument may print either
    /// way); level arguments are not compared (the left-hand side binds them as the prenex
    /// level parameters, and a level has no term rendering).
    fn is_self_application(
        &self,
        selfrec: &super::SelfRecord,
        gargs: &[Arg<Rc<Term>>],
        cx: &mut Cx,
        m: &str,
    ) -> bool {
        fn norm(s: &str) -> &str {
            let s = s.trim();
            s.strip_prefix('(')
                .and_then(|r| r.strip_suffix(')'))
                .map(str::trim)
                .unwrap_or(s)
        }
        let visible: Vec<&Arg<Rc<Term>>> = gargs
            .iter()
            .filter(|a| a.info.visibility == Visibility::Visible)
            .collect();
        visible.len() == selfrec.args.len()
            && visible
                .iter()
                .zip(&selfrec.args)
                .all(|(a, want)| match want {
                    None => true,
                    Some(text) => {
                        norm(&crate::antt::show(&self.term(&a.value, cx, m))) == norm(text)
                    }
                })
    }

    /// A Level-typed term as a level expression.
    pub fn level(&self, t: &Term, cx: &Cx) -> Option<Lvl> {
        match t {
            Term::Var(x, args) if args.is_empty() => match cx.lookup(*x)? {
                l if matches!(l.kind, LocalKind::Level) => Some(Lvl::Var(l.name.clone())),
                _ => None,
            },
            Term::Def(f, args) if f.is(LZERO) && args.is_empty() => Some(Lvl::Lit(0)),
            Term::Def(f, args) if f.is(LSUC) && args.len() == 1 => {
                match self.level(&args[0].value, cx)? {
                    Lvl::Lit(n) => Some(Lvl::Lit(n + 1)),
                    Lvl::Plus(l, n) => Some(Lvl::Plus(l, n + 1)),
                    l => Some(Lvl::Plus(Box::new(l), 1)),
                }
            }
            Term::Def(f, args) if f.is(LMAX) && args.len() == 2 => Some(Lvl::Max(
                Box::new(self.level(&args[0].value, cx)?),
                Box::new(self.level(&args[1].value, cx)?),
            )),
            // transp/comp take ℓ : I → Level; the library only ever passes a constant
            Term::Lam(_, _, body) if !body.mentions(0) => {
                let lowered = db::subst(body, 0, &[Rc::new(Term::Unknown)]);
                self.level(&lowered, cx)
            }
            // a level the library NAMES by a definition — 'ℓ' : Level ; ℓ' = _' in a where
            // block (Homotopy.Connected), solved by Agda to 'ℓX ⊔ ℓY' over the block's telescope,
            // or Pushout.Properties' 'ℓ* = ℓ-maxList (ℓ₁ ∷ ℓ₂ ∷ … ∷ [])': unfold it (one
            // all-variable clause, or ℓ-maxList's two constructor clauses by matching) and read
            // the result. antt has no Level-valued definitions, so there is nothing else such a
            // name could become; left unread, the whole level group of the application would
            // be dropped and the level left for antt to infer, which a where-helper's own
            // signature typically does not determine.
            Term::Def(f, args) if self.is_level_function(f) => {
                let t = self
                    .unfold_once(f, args)
                    .or_else(|| self.unfold_match(f, args))?;
                self.level(&t, cx)
            }
            _ => None,
        }
    }

    fn sort(&self, s: &Sort, cx: &Cx) -> Ex {
        match s {
            Sort::Set(t) => match self.level(t, cx) {
                Some(l) => Ex::Type(l),
                None => self.hole("a universe whose level is not a level expression"),
            },
            Sort::Lit(n) => Ex::Type(Lvl::Lit(*n)),
            Sort::Prop(_) | Sort::PropLit(_) => self.hole("Prop (antt has no Prop)"),
            Sort::Inf(_) => self.hole("Setω (antt has no Typeω)"),
            Sort::Unknown => Ex::Under,
        }
    }

    /// Translate a term in context.
    pub fn term(&self, t: &Term, cx: &mut Cx, m: &str) -> Ex {
        match t {
            Term::Var(x, args) => {
                let Some(local) = cx.lookup(*x).cloned() else {
                    return self.hole(format!("unbound de Bruijn index {x}"));
                };
                let head = match &local.kind {
                    LocalKind::Proof => return Ex::Under,
                    LocalKind::Level => {
                        return self.hole(format!("the level {} used as a term", local.name));
                    }
                    LocalKind::Dim => Ex::Dim(Dim::Var(local.name.clone())),
                    LocalKind::RecordSelf(r) | LocalKind::RecordSelfAs(r, _) => {
                        // projections of the record value under construction are handled at
                        // the Def; a bare use is not expressible
                        let _ = r;
                        return self.hole("the record value itself inside its declaration");
                    }
                    LocalKind::Term(_) => Ex::name(local.name.clone()),
                };
                // the stored type lives in the context where the variable was bound
                let ty = match &local.kind {
                    LocalKind::Term(Some(ty)) => Some(Rc::new(db::shift(ty, (*x + 1) as isize, 0))),
                    _ => None,
                };
                self.apply_plain(head, ty, args, cx, m)
            }
            Term::Def(f, args) => self.apply_def(f, args, cx, m),
            Term::Con(c, args) => self.apply_con(c, args, cx, m),
            Term::Lam(_, x, body) => {
                let name = cx.bind(x, LocalKind::Term(None));
                let b = self.term(body, cx, m);
                cx.pop(1);
                Ex::lam(vec![LamB::Plain(name)], b)
            }
            Term::PatLam(clauses, args) => {
                // applied to constructor-headed arguments on which a clause matches
                // syntactically, the pattern λ ι-reduces; at a RECORD pattern it reduces on any
                // argument, through the projections (Agda's record-pattern
                // translation: the normal forms Agda stores elsewhere in the same declaration
                // — a 'refl' at 'g (f x)' — have already taken that step, so the unreduced λ
                // would not even agree with them). antt refuses the applied-λ shape: it does
                // not infer a λ in head position.
                let reducible = |a: &Arg<Rc<Term>>, p: Option<&Arg<crate::syntax::Pattern>>| {
                    matches!(&*a.value, Term::Con(..) | Term::Lit(Literal::Nat(_)))
                        || matches!(p, Some(p) if self.is_record_pattern(&p.value))
                };
                if let Some(c0) = clauses.iter().find(|c| c.body.is_some())
                    && args
                        .iter()
                        .enumerate()
                        .any(|(k, a)| reducible(a, c0.pats.get(k)))
                    && let Some(t) = self.match_clauses(clauses, args)
                {
                    return self.term(&t, cx, m);
                }
                // one already folded behind a private definition of this declaration (fold.rs):
                // that definition, applied
                if let Some((head, _)) = self.fold_pat_lam(None, clauses, cx, m) {
                    return self.apply_plain(head, None, args, cx, m);
                }
                // applied to plain names/dimensions (the common case: Agda applies the lifted
                // λ to variables), the cases can mention those directly — an applied
                // unannotated λ would not be inferable
                // (the live clauses' least arity: pat_lam evens longer ones down to it)
                let arity = clauses
                    .iter()
                    .filter(|c| c.body.is_some())
                    .map(|c| c.pats.len())
                    .min()
                    // an all-absurd pattern λ applied to names is
                    // 'elim x [ ]' on one of them, not an applied λ
                    .or_else(|| clauses.first().map(|c| c.pats.len()))
                    .unwrap_or(0);
                let visible: Vec<&Arg<Rc<Term>>> = args
                    .iter()
                    .filter(|a| a.info.visibility == Visibility::Visible)
                    .collect();
                if arity > 0 && visible.len() >= arity && visible.len() == args.len() {
                    let rendered: Vec<Ex> = {
                        // the λ's arguments are not at the stated type
                        let _restore = ExpectGuard::clear(&self.expected);
                        visible[..arity]
                            .iter()
                            .map(|a| self.term(&a.value, cx, m))
                            .collect()
                    };
                    let plain = |e: &Ex| {
                        matches!(e, Ex::Name(n) if !n.contains(' ')) || matches!(e, Ex::Dim(_))
                    };
                    // an argument that is not a plain name is bound by an untyped 'let' first
                    // — antt infers a let's subject, and applications of definitions and
                    // variables are inferable (constructors and λs are not: those keep the
                    // applied-λ shape, which antt will refuse with a located message)
                    let inferable = |t: &Term| matches!(t, Term::Var(..) | Term::Def(..));
                    if rendered
                        .iter()
                        .zip(&visible[..arity])
                        .all(|(e, a)| plain(e) || inferable(&a.value))
                    {
                        let mut lets: Vec<(String, Ex)> = Vec::new();
                        let mut names: Vec<String> = Vec::new();
                        for (e, a) in rendered.iter().zip(&visible[..arity]) {
                            if plain(e) {
                                names.push(crate::antt::show(e));
                            } else {
                                // a name reserved, not bound: the clauses' indices continue
                                // straight into the enclosing context; an imported definition
                                // spelled alike is written qualified under it (cx.reserved) —
                                // also in a later subject, which stands under this let: hence
                                // rendered again now that the earlier names are reserved
                                let subject = if lets.is_empty() {
                                    e.clone()
                                } else {
                                    let _restore = ExpectGuard::clear(&self.expected);
                                    self.term(&a.value, cx, m)
                                };
                                // (the plain arguments were rendered before any reservation: an
                                // imported name among them that is spelled like the let's
                                // name would be captured by it, so the let is primed past them)
                                let y = loop {
                                    let y = cx.reserve("e");
                                    if !rendered
                                        .iter()
                                        .any(|r| plain(r) && crate::antt::show(r) == y)
                                    {
                                        break y;
                                    }
                                };
                                names.push(y.clone());
                                lets.push((y, subject));
                            }
                        }
                        let (e, consumed) = self.pat_lam(clauses, Some(names), cx, m);
                        let e = if consumed {
                            self.apply_plain(e, None, &args[arity..], cx, m)
                        } else {
                            self.apply_plain(e, None, args, cx, m)
                        };
                        // (a let whose name the result never mentions — the λ fallback, which
                        // re-renders the arguments itself — is dropped)
                        return lets.into_iter().rev().fold(e, |body, (y, subject)| {
                            if !body.mentions(&y) {
                                return body;
                            }
                            Ex::name(format!(
                                "(let {y} = {} in {})",
                                crate::antt::show(&subject),
                                crate::antt::show(&body)
                            ))
                        });
                    }
                }
                let (e, _) = self.pat_lam(clauses, None, cx, m);
                self.apply_plain(e, None, args, cx, m)
            }
            Term::Pi(a, x, b) => self.pi(a, x, b, cx, m),
            Term::Sort(s) => self.sort(s, cx),
            Term::Lit(l) => self.literal(l, cx, m),
            // (fold.rs) the emitter's own mark for a folded λ applied: levels, then arguments
            Term::Meta(s, args) if let Some((nlev, name)) = super::fold::marked(s) => {
                let nlev = nlev.min(args.len());
                let levels: Option<Vec<Lvl>> = args[..nlev]
                    .iter()
                    .map(|a| self.level(&a.value, cx))
                    .collect();
                let mut head = vec![];
                if let Some(lv) = levels
                    && !lv.is_empty()
                {
                    head.push(EArg::Lvls(lv));
                }
                let head = Ex::app(Ex::name(name.to_string()), head);
                self.apply_plain(head, None, &args[nlev..], cx, m)
            }
            Term::Meta(..) | Term::Unknown => Ex::Under,
        }
    }

    fn literal(&self, l: &Literal, cx: &Cx, m: &str) -> Ex {
        match l {
            Literal::Nat(n) if *n <= 64 => {
                let find = |t: &str| self.lib.order.iter().find(|q| q.is(t)).cloned();
                match (
                    find("Agda.Builtin.Nat.Nat.zero"),
                    find("Agda.Builtin.Nat.Nat.suc"),
                ) {
                    (Some(z), Some(s)) => {
                        let mut e = Ex::name(self.refer_in(&z, m, cx));
                        for _ in 0..*n {
                            e = Ex::apply(Ex::name(self.refer_in(&s, m, cx)), [e]);
                        }
                        e
                    }
                    _ => self.hole(format!("the literal {n} (ℕ is not in the dump)")),
                }
            }
            other => self.hole(format!("the literal {other:?}")),
        }
    }

    fn pi(&self, a: &Arg<Rc<Term>>, x: &str, b: &Rc<Term>, cx: &mut Cx, m: &str) -> Ex {
        if is_def(&a.value, LEVEL) {
            return self.hole("a Level quantifier inside a type (levels are prenex in antt)");
        }
        if let Term::Def(f, fargs) = &*a.value
            && f.is(ISONE)
            && fargs.len() == 1
        {
            // (o : IsOne φ) → B  is the partial type  [φ] → B
            let Some(c) = self.cof(&fargs[0].value, cx) else {
                return self.hole("IsOne of a non-cofibration");
            };
            cx.push("o".into(), LocalKind::Proof);
            let body = self.term(b, cx, m);
            cx.pop(1);
            return Ex::Partial(c, Box::new(body));
        }
        if let Some(mark) = a.info.mark() {
            return self.marked(mark);
        }
        if is_def(&a.value, INTERVAL) {
            // (i : 𝕀) → B; if B is a cubical subtype it must be parenthesized, which the
            // printer does for a Sub under a Π (Sub prints at application level… no: force it)
            let name = cx.bind(if x == "_" { "i" } else { x }, LocalKind::Dim);
            let body = self.term(b, cx, m);
            cx.pop(1);
            // a Π over 𝕀 directly into 'A [sys]' would read as an extension type: antt wants
            // the subtype parenthesized, and our Pi printer prints the codomain at binder
            // level, so wrap a Sub codomain in a trivial let-free paren via Tuple of one? No —
            // use the printer's rule: Ex::Sub prints with its head at ATOM and the whole at
            // APP; as a Π codomain it is printed bare. Mark it so decl printing parenthesizes.
            let body = match body {
                Ex::Sub(..) => Ex::Tuple(vec![body]),
                other => other,
            };
            return Ex::pi(
                vec![PiB {
                    names: vec![name],
                    ty: Ex::I,
                    implicit: false,
                }],
                body,
            );
        }
        let dom = self.term(&a.value, cx, m);
        let mentioned = b.mentions(0);
        let name = cx.bind(x, LocalKind::Term(Some(a.value.clone())));
        let body = self.term(b, cx, m);
        cx.pop(1);
        let names = if mentioned || a.info.visibility != Visibility::Visible {
            vec![name]
        } else {
            vec![]
        };
        // nested implicit Πs are not allowed in antt: explicit here; declaration signatures
        // are built by decl.rs from the Sig, not through this path
        Ex::pi(
            vec![PiB {
                names,
                ty: dom,
                implicit: false,
            }],
            body,
        )
    }

    /// Apply a head whose Agda type may be known (variables): hidden arguments become
    /// explicit, interval expressions go through the fillers.
    pub fn apply_plain(
        &self,
        head: Ex,
        ty: Option<Rc<Term>>,
        args: &[Arg<Rc<Term>>],
        cx: &mut Cx,
        m: &str,
    ) -> Ex {
        let mut e = head;
        let mut ty = ty;
        // arguments are not at the stated type (only when there are any: with none, the head
        // IS the term at hand)
        let _restore = (!args.is_empty()).then(|| ExpectGuard::clear(&self.expected));
        for a in args {
            // A proof of IsOne is never written. The head's type says where one stands: a Π over IsOne,
            // or a partial element's type.
            let wants_proof = match ty.as_deref() {
                Some(Term::Pi(dom, _, _)) => is_def(&dom.value, ISONE),
                Some(Term::Def(f, _)) => f.is(PARTIAL) || f.is(PARTIALP),
                _ => false,
            };
            // Where the type does not say, a proof is known by what it is: a proof variable, or one of
            // Agda's three proofs. Any other irrelevant argument is printed, as it is at a definition
            // or a constructor. (The mark is a hole where the head's type is stated.)
            let is_proof = match &*a.value {
                Term::Var(x, on) => {
                    on.is_empty()
                        && matches!(cx.lookup(*x).map(|l| &l.kind), Some(LocalKind::Proof))
                }
                Term::Def(f, _) => f.is(ITISONE) || f.is(ISONE1) || f.is(ISONE2),
                _ => false,
            };
            if wants_proof || (!a.info.relevant && is_proof) {
                ty = pi_body(&ty, &a.value);
                continue;
            }
            // the argument as the rest of the type sees it: a folded λ by its name (fold.rs)
            let mut inst = a.value.clone();
            e = match &ty {
                // the domain is known: a partial-element argument ('[φ] → A', Agda's λ over
                // the IsOne proof) becomes a system or, on ⊤, its bare body — as for
                // definition heads. (A bare variable is read as an interval atom by
                // 'interval' and so stays on the plain path: no η-expansion here.)
                Some(t)
                    if let Term::Pi(dom, _, _) = &**t
                        && self.interval(&a.value, cx).is_none() =>
                {
                    let (arg, rep) = self.eta_arg_f(&dom.value, &a.value, cx, m, true);
                    if let Some(r) = rep {
                        inst = r;
                    }
                    Ex::app(e, vec![EArg::Ex(arg)])
                }
                _ => self.apply_one(e, &ty, &a.value, cx, m),
            };
            ty = if self
                .interval(&a.value, cx)
                .is_some_and(|it| it.atomic().is_none())
            {
                None
            } else {
                result_body(&ty, &inst)
            };
        }
        self.eta_lines(e, ty, cx)
    }

    /// A head whose remaining type starts with Π binders over 𝕀 stands, in Agda, equally for
    /// a path; antt keeps the two apart but checks a λ against either, so η-expand those
    /// binders: 'f' becomes 'λ i j. f i j'. (No-op when the type is unknown or not a line.)
    pub fn eta_lines(&self, e: Ex, ty: Option<Rc<Term>>, cx: &mut Cx) -> Ex {
        let mut names = Vec::new();
        let mut cur = ty;
        while let Some(t) = cur.clone()
            && let Term::Pi(a, x, b) = &*t
            && is_def(&a.value, INTERVAL)
        {
            names.push(cx.bind(if x == "_" { "i" } else { x }, LocalKind::Dim));
            cur = Some(b.clone());
        }
        if names.is_empty() {
            return e;
        }
        let body = Ex::apply(e, names.iter().map(|n| Ex::Dim(Dim::Var(n.clone()))));
        cx.pop(names.len());
        Ex::lam(names.into_iter().map(LamB::Plain).collect(), body)
    }

    /// One explicit application, routing interval expressions through the fillers (the
    /// dependent ones when the head's type says its codomain varies with the dimension).
    fn apply_one(
        &self,
        head: Ex,
        head_ty: &Option<Rc<Term>>,
        arg: &Term,
        cx: &mut Cx,
        m: &str,
    ) -> Ex {
        if let Some(it) = self.interval(arg, cx) {
            if it.atomic().is_none()
                && let Some(fam) = self.line_family(head_ty, cx, m)
            {
                return self.at_interval_dep(head, fam, &it, cx);
            }
            // a line whose type is known and constant: the fillers get their '{A = …}' — left
            // implicit it is a metavariable antt solves, but a solved-and-glued meta against its
            // inlined solution sends the clause compiler's confirmation into full normalization
            // (measured: Cubical.HITs.S1.Base.intLoop-hom 5.8 M steps unannotated, 53 k annotated)
            let ann = if it.atomic().is_none() {
                self.line_const(head_ty)
                    .and_then(|t| self.annotation_of(&t, cx, m))
            } else {
                None
            };
            return self.at_interval_ann(head, ann.as_ref(), &it, cx);
        }
        let a = self.term(arg, cx, m);
        Ex::app(head, vec![EArg::Ex(a)])
    }

    /// If a head of this type, applied to a dimension, has a codomain that does NOT depend on
    /// it: that codomain as an antt type. None = dependent or unknown. (The complement of
    /// 'line_family'.)
    fn line_const(&self, ty: &Option<Rc<Term>>) -> Option<Rc<Term>> {
        let ty = ty.as_ref()?;
        match &**ty {
            Term::Pi(a, _, body) if is_def(&a.value, INTERVAL) && !body.mentions(0) => {
                // instantiate the (unused) binder away
                Some(Rc::new(db::inst(body, &Rc::new(Term::Unknown))))
            }
            Term::Def(f, args) if (f.is(PATHP) || f.is(CORE_PATHP)) && args.len() >= 2 => {
                match &*args[1].value {
                    Term::Lam(_, _, body) if !body.mentions(0) => {
                        Some(Rc::new(db::inst(body, &Rc::new(Term::Unknown))))
                    }
                    _ => None,
                }
            }
            Term::Def(f, args) if (f.is(PATH_EQ) || f.is(CORE_PATH)) && args.len() >= 2 => {
                Some(args[1].value.clone())
            }
            _ => None,
        }
    }

    /// A filler's '{A = T}' from the line's point type: a partial or subtype codomain is read
    /// through to its underlying type (under its cofibration antt checks the element at that
    /// type; the pretype itself is not a 'Type ℓ'); a type that would print a placeholder '_'
    /// (an argument Agda erased from the stored type) or a translator hole '?' is no annotation
    /// — antt cannot type a bare '_' there, and a hole would only block — and rendering it then
    /// leaves no trace in the declaration's holes or references.
    fn annotation_of(&self, ty: &Rc<Term>, cx: &mut Cx, m: &str) -> Option<Ex> {
        let mut t = ty.clone();
        loop {
            let next = match &*t {
                Term::Def(f, a) if f.is(PARTIAL) && a.len() == 3 => a[2].value.clone(),
                // PartialP's family is a λ over the proof, which the type cannot use
                Term::Def(f, a) if f.is(PARTIALP) && a.len() == 3 => match &*a[2].value {
                    Term::Lam(_, _, body) => Rc::new(db::inst(body, &Rc::new(Term::Unknown))),
                    _ => return None,
                },
                Term::Def(f, a) if (f.is(SUB) || f.is(CORE_SUB)) && a.len() >= 2 => {
                    a[1].value.clone()
                }
                Term::Pi(d, _, b) if matches!(&*d.value, Term::Def(f, _) if f.is(ISONE)) => {
                    Rc::new(db::inst(b, &Rc::new(Term::Unknown)))
                }
                _ => break,
            };
            t = next;
        }
        let snap = self.snapshot();
        let e = self.term(&t, cx, m);
        let bad = crate::antt::show(&e)
            .split(|c: char| c.is_whitespace() || "(){}[],".contains(c))
            .any(|tok| tok == "_" || tok == "?");
        if bad {
            self.restore(&snap);
            return None;
        }
        Some(e)
    }

    /// If a head of this type, applied to a dimension, has a codomain that depends on it: the
    /// family as an antt expression of type 𝕀 → Type. None = constant or unknown.
    fn line_family(&self, ty: &Option<Rc<Term>>, cx: &mut Cx, m: &str) -> Option<Ex> {
        let ty = ty.as_ref()?;
        match &**ty {
            Term::Pi(a, x, body) if is_def(&a.value, INTERVAL) => {
                if !body.mentions(0) {
                    return None;
                }
                let i = cx.bind(if x == "_" { "i" } else { x }, LocalKind::Dim);
                let b = self.term(body, cx, m);
                cx.pop(1);
                Some(Ex::lam(vec![LamB::Plain(i)], b))
            }
            Term::Def(f, args) if (f.is(PATHP) || f.is(CORE_PATHP)) && args.len() >= 2 => {
                match &*args[1].value {
                    Term::Lam(_, _, body) if !body.mentions(0) => None,
                    fam => Some(self.term(fam, cx, m)),
                }
            }
            _ => None,
        }
    }

    /// Install 't' (rendered later, under whatever binders intervene) as the expected type;
    /// returns the previous one for the caller to restore.
    /// Render under 't' as the expected type (restored afterward, whatever 'f' does).
    pub(super) fn with_expected<R>(
        &self,
        t: Option<Rc<Term>>,
        cx: &mut Cx,
        f: impl FnOnce(&Self, &mut Cx) -> R,
    ) -> R {
        let saved = self.expect(t, cx);
        let out = f(self, cx);
        *self.expected.borrow_mut() = saved;
        out
    }

    fn expect(&self, t: Option<Rc<Term>>, cx: &Cx) -> Option<(Rc<Term>, usize)> {
        let prev = self.expected.borrow().clone();
        *self.expected.borrow_mut() = t.map(|t| (t, cx.locals.len()));
        prev
    }

    /// The expected type, shifted into the current context.
    fn expected_at(&self, cx: &Cx) -> Option<Rc<Term>> {
        let (t, depth) = self.expected.borrow().clone()?;
        let delta = cx.locals.len().checked_sub(depth)?;
        Some(Rc::new(crate::syntax::db::shift(&t, delta as isize, 0)))
    }

    /// A constructor's or a record literal's field. With its type 'ty' (the stated type gave the
    /// parameters) it is rendered at that type, so that a literal inside it has its type in
    /// turn, and a lemma given η-contracted is expanded (eta_hidden), under the λs of a λ value
    /// too. Without 'ty' only a value that is no λ is expanded, by the binders' 'shape' (the
    /// field's declared type, uninstantiated).
    fn field_value(
        &self,
        ty: Option<Rc<Term>>,
        shape: Option<&Term>,
        value: &Term,
        cx: &mut Cx,
        m: &str,
    ) -> Ex {
        match (&ty, value) {
            (Some(t), Term::Lam(..)) => {
                let t = t.clone();
                self.with_expected(ty, cx, |em, cx| em.eta_arg(&t, value, cx, m))
            }
            _ => {
                let expanded = ty
                    .as_deref()
                    .or(shape)
                    .and_then(|t| eta_hidden(self, t, value));
                let value = expanded.as_ref().unwrap_or(value);
                self.with_expected(ty, cx, |em, cx| em.term(value, cx, m))
            }
        }
    }

    fn apply_con(&self, c: &QName, args: &[Arg<Rc<Term>>], cx: &mut Cx, m: &str) -> Ex {
        // the stated type is this constructor term's, not its arguments': read it, then clear
        // it for everything rendered below (restored on return)
        let stated_ty = self.expected_at(cx);
        let _restore = ExpectGuard::clear(&self.expected);
        if c.is(I0) {
            return Ex::Dim(Dim::Zero);
        }
        if c.is(I1) {
            return Ex::Dim(Dim::One);
        }
        if c.is(TT) {
            return self.prim_ex("tt", cx);
        }
        let Some((owner, npars)) = self.ctors.get(c).cloned() else {
            return self.hole(format!("constructor {} of an undumped type", c.text));
        };
        let fields = if args.len() >= npars {
            &args[npars..]
        } else {
            &[][..]
        };
        // the enclosing construct's stated type, when it is this data or record type applied
        // (possibly behind a definition that unfolds to it, four δ-steps at most: an alias and a
        // module-application copy or two), carries the type's parameters, which Agda's
        // constructor terms do not store: each field is then rendered at its declared type
        // under them, so that a constructor or a constructor line inside it ('inl (merid x i)',
        // 'merid (push a b (~ k)) j') has its type in turn, and a constructor LINE takes its
        // filler's annotation from it (below)
        let stated_def: Option<Term> = stated_ty.as_ref().and_then(|t| {
            let mut t = (**t).clone();
            for unfolded in 0..=4 {
                match &t {
                    Term::Def(d, dargs) if *d == owner && dargs.len() >= npars => return Some(t),
                    Term::Def(d, dargs) if unfolded < 4 => t = self.unfold_once(d, dargs)?,
                    _ => return None,
                }
            }
            None
        });
        let params: Option<Vec<Arg<Rc<Term>>>> = stated_def.as_ref().and_then(|t| match t {
            Term::Def(_, dargs) => Some(dargs[..npars].to_vec()),
            _ => None,
        });
        if let Some(rec) = self.records.get(&owner) {
            // a record constructor: tuple for Σ, literal otherwise; short of its fields,
            // η-expanded over the missing ones (below)
            let explicit: Vec<&Arg<Rc<Term>>> = fields.iter().collect();
            if explicit.len() > rec.fields.len() {
                return self.hole(format!("record constructor {} over-applied", c.text));
            }
            // under-applied ('lift' passed as a function, 'isOfHLevelRetract n lower lift …'):
            // η-expanded over the missing fields, 'λ lower. record { lower = lower }' — antt
            // has no constructor function for a record. The binders are reserved before the
            // given arguments are rendered, so that a reference in them spelled alike is
            // qualified (refer_in) rather than captured
            let missing: Vec<String> = rec.fields[explicit.len()..]
                .iter()
                .map(|f| {
                    // the field's own last name segment ('snd', 'lower'), not its antt
                    // spelling ('1' for a Σ component)
                    let seg = f.text.rsplit('.').next().unwrap_or("x");
                    cx.reserve(&crate::names::sanitize(seg))
                })
                .collect();
            // each field at its declared type under the stated parameters and the fields before it
            // (the constructor's own signature: parameters, then fields), so that a literal
            // inside it has its type in turn and a field given η-contracted is expanded
            // (field_value)
            let con_sig = self.sig(c);
            let mut xs: Vec<Ex> = explicit
                .iter()
                .zip(&rec.fields)
                .enumerate()
                .map(|(k, (a, f))| {
                    let ty: Option<Rc<Term>> = params.as_ref().and_then(|ps| {
                        let b = con_sig.as_ref()?.binders.get(npars + k)?;
                        let mut pre = ps.clone();
                        pre.extend(fields[..k].iter().cloned());
                        Some(inst_binder(&b.ty, 0, &pre))
                    });
                    // (the projection's own type, past its parameter binders and its record
                    // binder, for its binders' shape only)
                    let shape = self.entry(f).and_then(|e| {
                        let mut shape = &*e.ty;
                        for _ in 0..=npars {
                            let Term::Pi(_, _, b) = shape else {
                                return None;
                            };
                            shape = b;
                        }
                        Some(shape.clone())
                    });
                    self.field_value(ty, shape.as_ref(), &a.value, cx, m)
                })
                .collect();
            xs.extend(missing.iter().map(|x| Ex::name(x.clone())));
            let lit = if self.is_sigma(&owner) {
                Ex::Tuple(xs)
            } else {
                // (noted for the import lists only: a record literal prints no record name)
                self.refer(&owner, m);
                Ex::Record(
                    rec.fields
                        .iter()
                        .zip(xs)
                        .map(|(f, e)| (self.field_local(f), e))
                        .collect(),
                )
            };
            if missing.is_empty() {
                return lit;
            }
            return Ex::lam(missing.into_iter().map(LamB::Plain).collect(), lit);
        }
        // a data constructor: its own fields, hidden ones by name from its signature
        let name = self.refer_in(c, m, cx);
        let Some(sig) = self.sig(c) else {
            return self.hole(format!("no type for {}", c.text));
        };
        let field_ty = |k: usize| -> Option<Rc<Term>> {
            let b = sig.binders.get(npars + k)?;
            let mut pre = params.clone()?;
            pre.extend(fields[..k].iter().cloned());
            Some(inst_binder(&b.ty, 0, &pre))
        };
        let mut out = Vec::new();
        for (k, a) in fields.iter().enumerate() {
            match sig.binders.get(npars + k) {
                Some(b) if b.slot == Slot::Implicit => {
                    if !matches!(&*a.value, Term::Unknown) {
                        out.push(EArg::Imp(imp_name(&b.name), self.term(&a.value, cx, m)));
                    }
                }
                Some(b) if b.slot == Slot::Dropped => {}
                _ => {
                    if let Some(it) = self.interval(&a.value, cx) {
                        if let Some(d) = it.atomic() {
                            out.push(EArg::Ex(Ex::Dim(d)));
                            continue;
                        }
                        let head = Ex::app(Ex::name(name.clone()), std::mem::take(&mut out));
                        let rest = &fields[k + 1..];
                        // a path dimension short of the constructor's LAST ('sym (δ a b p)' is
                        // 'λ i → δ a b p (~ i)' on rec→Gpd's two-dimensional δ): the line's
                        // points are themselves lines in the later dimensions, so the filler
                        // acts at THEIR type — the constructor's declared type past this
                        // dimension, a path type whose endpoints are the constructor's own
                        // faces in the later dimensions ('η a ≡ η b'), instantiated at the
                        // arguments written (the parameters, which the term does not store,
                        // print as '_' as below) — and never at the data type: a composition
                        // of lines in 'H' does not hold their endpoints fixed, one in 'η a ≡ η b'
                        // does, and antt types 'δ a b p k' as a function of its last dimension,
                        // which it checks against that path type by η-expansion but not against
                        // 'H'. The dimensions are the declared type's literal PathP/≡ nesting,
                        // as decl.rs path_target reads them for the declaration; the type is
                        // then used as a variable's line type is (apply_one): a family when the
                        // later endpoints mention this dimension — rev_p, whose formal composite
                        // type antt cannot yet apply further —, else rev's '{A = …}'
                        let line_ty = self.entry(c).and_then(|e| {
                            args[..npars + k]
                                .iter()
                                .try_fold(e.ty.clone(), |t, a| result_body(&Some(t), &a.value))
                        });
                        let later_dims = matches!(
                            result_body(&line_ty, &a.value).as_deref(),
                            Some(Term::Def(f, _))
                                if f.is(PATHP) || f.is(CORE_PATHP) || f.is(PATH_EQ) || f.is(CORE_PATH)
                        );
                        if later_dims {
                            if let Some(fam) = self.line_family(&line_ty, cx, m) {
                                let e = self.at_interval_dep(head, fam, &it, cx);
                                return self.apply_plain(e, None, rest, cx, m);
                            }
                            if let Some(point) = self.line_const(&line_ty) {
                                // (rendered on trial like annotation_of's: a later endpoint the
                                // translator cannot spell would put a hole inside '{A = …}' —
                                // rolled back, leaving no trace, and the term to the old path;
                                // the parameters' '_' are wanted here, unlike there)
                                let snap = self.snapshot();
                                let ann = self.term(&point, cx, m);
                                let holed = crate::antt::show(&ann)
                                    .split(|c: char| c.is_whitespace() || "(){}[],".contains(c))
                                    .any(|tok| tok == "?");
                                if holed {
                                    self.restore(&snap);
                                } else {
                                    let e = self.at_interval_ann(head, Some(&ann), &it, cx);
                                    return self.apply_plain(e, None, rest, cx, m);
                                }
                            }
                        }
                        // the fillers cannot infer their type from a constructor line: give it —
                        // the data type at its parameters, which Agda's constructor terms do
                        // not store, so they print as '_' for antt to solve from the line's
                        // endpoints ('rev {A = Susp _} (λ k. merid a k) i' checks; the bare
                        // filler does not); an indexed family's indices are not recoverable
                        // here, those keep the bare filler
                        let indexed = self.sig(&owner).is_none_or(|s| s.binders.len() > npars);
                        // the stated type carries the real parameters; otherwise the
                        // constructor's own, unknown ones (a stated type that would print a
                        // placeholder or a hole is not used: rendered on trial, rolled back like
                        // annotation_of's)
                        let stated = stated_def.clone().and_then(|t| {
                            let snap = self.snapshot();
                            let e = self.term(&t, cx, m);
                            let bad = crate::antt::show(&e)
                                .split(|c: char| c.is_whitespace() || "(){}[],".contains(c))
                                .any(|tok| tok == "_" || tok == "?");
                            if bad {
                                self.restore(&snap);
                                None
                            } else {
                                Some(e)
                            }
                        });
                        // (four δ-steps above: an alias and a module-application copy or two
                        // is the realistic distance to the data type)
                        let ann = match stated {
                            Some(e) => Some(e),
                            None => (args.len() >= npars && !indexed).then(|| {
                                self.term(&Term::Def(owner.clone(), args[..npars].to_vec()), cx, m)
                            }),
                        };
                        let e = self.at_interval_ann(head, ann.as_ref(), &it, cx);
                        return self.apply_plain(e, None, rest, cx, m);
                    }
                    let shape = sig.binders.get(npars + k).map(|b| (*b.ty).clone());
                    let ex = self.field_value(field_ty(k), shape.as_ref(), &a.value, cx, m);
                    out.push(EArg::Ex(ex));
                }
            }
        }
        Ex::app(Ex::name(name), out)
    }

    /// Prelude's p ∙ q is DEFINED as refl ∙∙ p ∙∙ q and compPath-filler p q as
    /// doubleCompPath-filler refl p q, and Agda uses those equations silently: with refl as its
    /// first line the double composite's i = 0 tube, refl (~ k), reduces to x. antt cannot follow
    /// — the generated _∙∙_∙∙_ renders that tube for a VARIABLE p, as rev (λ k'. p k') k, which
    /// at a constant line is a stuck composite (no regularity) — so wherever Agda's elaborated
    /// term has the double form at a syntactically constant first line ('λ _ → x', or Prelude's
    /// refl short of a dimension) it is printed FOLDED, by those equations read right to left:
    /// '_∙∙_∙∙_ {ℓ} {A} {x} {y} {z} {w} refl q r …' ↦ '_∙_ {ℓ} {A} {y} {z} {w} q r …', and
    /// likewise doubleCompPath-filler ↦ compPath-filler. Inside _∙_ and compPath-filler
    /// themselves the fold would be a self-reference; there the double form is δ-UNFOLDED one
    /// step instead (η-expanded over its dimension when Agda's clause left it short), which
    /// makes their generated bodies Agda's normal forms at refl — the constant line then meets
    /// the fillers' own "a constant line at a filler is its point" rule. Ok(Some(the rewritten
    /// term)) in either case, Ok(None) for anything else, Err(why) for a translator hole (the
    /// home definition's clause no longer unfolds).
    fn fold_refl_composite(
        &self,
        f: &QName,
        args: &[Arg<Rc<Term>>],
    ) -> Result<Option<Term>, String> {
        const DCOMP: &str = "Cubical.Foundations.Prelude._∙∙_∙∙_";
        const DCOMP_FILLER: &str = "Cubical.Foundations.Prelude.doubleCompPath-filler";
        const COMP: &str = "Cubical.Foundations.Prelude._∙_";
        const COMP_FILLER: &str = "Cubical.Foundations.Prelude.compPath-filler";
        let (target, arity) = if f.is(DCOMP) {
            (COMP, 10) // ℓ A x y z w p q r i
        } else if f.is(DCOMP_FILLER) {
            (COMP_FILLER, 11) // ℓ A x y z w p q r j i
        } else {
            return Ok(None);
        };
        // ℓ A x y z w p …: p must be there and be a constant line
        let Some(p) = args.get(6) else {
            return Ok(None);
        };
        // ('mentions' counts a reflected 'unknown' as mentioning nothing; Agda dumps 'unknown' only
        // for irrelevant arguments and dropped projection-like parameters, neither of which can
        // carry an endpoint of the line)
        let constant = match &*p.value {
            Term::Lam(_, _, body) => !body.mentions(0),
            Term::Def(g, gargs) => g.is("Cubical.Foundations.Prelude.refl") && gargs.len() <= 3,
            _ => false,
        };
        if !constant {
            return Ok(None);
        }
        let home = self
            .current_def
            .borrow()
            .as_ref()
            .is_some_and(|c| c.is(COMP) || c.is(COMP_FILLER));
        if home {
            // δ: one step of the double form's own clause, over its full arity
            let stuck = || {
                format!(
                    "{} inside its own single form did not unfold (its clause shape changed?)",
                    f.text
                )
            };
            if args.len() >= arity {
                return self.unfold_once(f, args).map(Some).ok_or_else(stuck);
            }
            let short = arity - args.len();
            let mut full: Vec<Arg<Rc<Term>>> = args
                .iter()
                .map(|a| Arg {
                    info: a.info,
                    value: Rc::new(db::shift(&a.value, short as isize, 0)),
                })
                .collect();
            for k in (0..short).rev() {
                full.push(vis(Rc::new(Term::Var(k, vec![]))));
            }
            let Some(mut t) = self.unfold_once(f, &full) else {
                return Err(stuck());
            };
            // innermost binder first: i, then j outside it
            for k in 0..short {
                let name = if k == 0 { "i" } else { "j" };
                t = Term::Lam(Visibility::Visible, name.into(), Rc::new(t));
            }
            return Ok(Some(t));
        }
        let Some(g) = self.lib.order.iter().find(|x| x.is(target)).cloned() else {
            return Ok(None); // a dump without Prelude's single forms: leave the double one
        };
        let mut out: Vec<Arg<Rc<Term>>> = Vec::with_capacity(args.len() - 2);
        out.extend_from_slice(&args[..2]); // ℓ, A
        out.extend_from_slice(&args[3..6]); // y, z, w become _∙_'s x, y, z
        out.extend_from_slice(&args[7..]); // q, r and whatever the composite is applied to
        Ok(Some(Term::Def(g, out)))
    }

    /// One warning line for each label that --qualified-labels gives to two or more fields (a file
    /// 'A/B.agda' beside a module B of 'A.agda'; a '-' inside an Agda name). None without the flag.
    pub fn labels_written_alike(&self) -> Vec<String> {
        if !self.qualified_labels {
            return Vec::new();
        }
        let mut by_spelling: BTreeMap<String, Vec<&QName>> = BTreeMap::new();
        for (f, fi) in &self.fields {
            if !self.is_sigma(&fi.record) {
                by_spelling.entry(self.field_local(f)).or_default().push(f);
            }
        }
        by_spelling
            .into_iter()
            .filter(|(_, fs)| fs.len() > 1)
            .map(|(spelling, mut fs)| {
                fs.sort_by(|a, b| (&a.text, a.module_hash).cmp(&(&b.text, b.module_hash)));
                // (the two Agda names may read alike too: the file's module tells them apart)
                let names: Vec<String> = fs
                    .iter()
                    .map(|f| match self.names.get(&self.fields[*f].record) {
                        Some(n) => format!("{} declared in the file of module {}", f.text, n.file),
                        None => format!("{} of a record that has no emitted name", f.text),
                    })
                    .collect();
                format!(
                    "--qualified-labels: warning: {} different fields are written '{spelling}', so this label alone does not say which record is meant: {}. Every module is still emitted. Either rename one of these Agda modules or records, or have each tool that reads labels without types treat this label as ambiguous.",
                    fs.len(),
                    names.join(", ")
                )
            })
            .collect()
    }

    /// The antt spelling of a record field (Σ's are positional). With --qualified-labels the
    /// record's module and name come first, parts joined by '-' ('Data-Pair-Pair-fst'): a label
    /// then says which record it belongs to, except those that 'labels_written_alike' reports.
    pub fn field_local(&self, f: &QName) -> String {
        let last = f.text.rsplit('.').next().unwrap_or(&f.text);
        let label = || self.names.spellings.name(crate::names::sanitize(last));
        match self.fields.get(f) {
            Some(fi) if self.is_sigma(&fi.record) => fi.index.to_string(),
            Some(fi) if self.qualified_labels => {
                let record = match self.names.get(&fi.record) {
                    Some(n) => format!("{}-{}", n.found_in.replace('.', "-"), n.local),
                    None => fi
                        .record
                        .text
                        .split('.')
                        .map(crate::names::sanitize)
                        .collect::<Vec<_>>()
                        .join("-"),
                };
                format!("{record}-{}", label())
            }
            _ => label(),
        }
    }

    fn apply_def(&self, f: &QName, args: &[Arg<Rc<Term>>], cx: &mut Cx, m: &str) -> Ex {
        // an application's arguments are not at the stated type
        let _restore = ExpectGuard::clear(&self.expected);
        // inside a case of a function rewritten to one 'elim' (decl.rs trunc_elim): a recursive
        // call through a recursive field of the case's constructor, every other argument the
        // clause's own variable, is that field's induction hypothesis applied to the field's own
        // arguments ('rec₊ hB g (f x)' ↦ 'fᴰ x'); any other self-call stays as written (and
        // is then antt's to refuse: inside an 'elim' expression it is not structural)
        let hyp = {
            let guard = self.rec_hyps.borrow();
            match guard.as_ref() {
                Some(rh)
                    if *f == rh.f
                        && args.len() == rh.expect.len()
                        && let Term::Var(y, us) = &*args[rh.k].value
                        && let Some(l) = cx.lookup(*y)
                        && let Some(h) = rh.hyps.get(&l.name)
                        && args.iter().enumerate().all(|(j, a)| {
                            j == rh.k
                                || (rh.later && j > rh.k)
                                || match (&rh.expect[j], &*a.value) {
                                    (None, _) => true,
                                    (Some(n), Term::Var(x, xs)) => {
                                        xs.is_empty() && cx.lookup(*x).is_some_and(|l| l.name == *n)
                                    }
                                    _ => false,
                                }
                        }) =>
                {
                    let mut us = us.clone();
                    if rh.later {
                        us.extend(args[rh.k + 1..].iter().cloned());
                    }
                    Some((h.clone(), us))
                }
                _ => None,
            }
        };
        if let Some((h, us)) = hyp {
            if let Some(rh) = self.rec_hyps.borrow_mut().as_mut() {
                rh.used.insert(h.clone());
            }
            return self.apply_plain(Ex::name(h), None, &us, cx, m);
        }
        if let Some(e) = self.builtin(f, args, cx, m) {
            return e;
        }
        // p ∙ q IS refl ∙∙ p ∙∙ q, and compPath-filler p q IS doubleCompPath-filler refl p q
        // (Prelude's definitions): a double composite or its filler at a syntactically constant
        // first line is printed folded (fold_refl_composite), or, inside _∙_ / compPath-filler
        // themselves, unfolded
        match self.fold_refl_composite(f, args) {
            Ok(Some(t)) => return self.term(&t, cx, m),
            Err(why) => return self.hole(why),
            Ok(None) => {}
        }
        // refl {ℓ} {A} {x} applied to a dimension is x (Agda reduces it; a translated 'refl … r'
        // would be right too, but under rev/meet/join the constant must be visible)
        if f.is("Cubical.Foundations.Prelude.refl") && args.len() >= 4 {
            let x = self.term(&args[2].value, cx, m);
            return self.apply_plain(x, None, &args[4..], cx, m);
        }
        // a record projection applied: e .f
        if let Some(fi) = self.fields.get(f).cloned() {
            let npars = self.records.get(&fi.record).map(|r| r.npars).unwrap_or(0);
            if args.len() > npars {
                let recv = &args[npars].value;
                let rest = &args[npars + 1..];
                let proj = self.field_local(f);
                // a projection of the very definition being built as a record literal
                // — 'g' applied to exactly the left-hand side's own visible arguments (compared
                // as printed text); any other application of g is a genuine recursive reference
                let selfrec = self.self_record.borrow().clone();
                if let Term::Def(g, gargs) = &**recv
                    && let Some(selfrec) = selfrec
                    && *g == selfrec.g
                    && self.is_self_application(&selfrec, gargs, cx, m)
                {
                    let fty = self.entry(f).map(|e| e.ty.clone());
                    let rest_ty = nth_pi_body(fty, npars + 1);
                    return self.apply_plain(
                        Ex::name(format!("{}{proj}", selfrec.prefix)),
                        rest_ty,
                        rest,
                        cx,
                        m,
                    );
                }
                // inside a record declaration, a projection of the record itself is the field
                if let Term::Var(x, vargs) = &**recv
                    && vargs.is_empty()
                    && let Some(l) = cx.lookup(*x)
                    && matches!(
                        l.kind,
                        LocalKind::RecordSelf(_) | LocalKind::RecordSelfAs(..)
                    )
                {
                    let head = match &l.kind {
                        LocalKind::RecordSelfAs(_, pre) => Ex::name(format!("{pre}{proj}")),
                        _ => Ex::name(proj),
                    };
                    return self.apply_plain(head, None, rest, cx, m);
                }
                // a projection of a constructor term is its field (ι): Agda keeps such redexes
                // in stored types ('fst (a , b)'), and antt cannot project a bare tuple literal
                if let Term::Con(c, cargs) = &**recv
                    && let Some((owner, cnpars)) = self.ctors.get(c)
                    && *owner == fi.record
                    && let Some(field) = cargs.get(cnpars + fi.index)
                {
                    let reduced = db::apply(&field.value, rest);
                    return self.term(&reduced, cx, m);
                }
                let r = self.term(recv, cx, m);
                let head = Ex::app(r, vec![EArg::Proj(proj)]);
                let fty = self.entry(f).map(|e| e.ty.clone());
                let rest_ty = nth_pi_body(fty, npars + 1);
                return self.apply_plain(head, rest_ty, rest, cx, m);
            }
            // unapplied projection: λ r. r .f
            let r = cx.bind("r", LocalKind::Term(None));
            let body = Ex::app(Ex::name(r.clone()), vec![EArg::Proj(self.field_local(f))]);
            cx.pop(1);
            return Ex::lam(vec![LamB::Plain(r)], body);
        }
        if matches!(self.entry(f).map(|e| &e.defn), Some(Defn::DataCons { .. })) {
            return self.apply_con(f, args, cx, m);
        }
        if !self.emitted.contains(f) {
            let why = match self.entry(f).map(|e| &e.defn) {
                Some(Defn::Prim) => {
                    format!("the Agda primitive {} (no antt counterpart yet)", f.text)
                }
                Some(_) if self.is_face_function(f) => {
                    format!("the system {} used other than at a composition", f.text)
                }
                Some(_) => format!("{} (not translated)", f.text),
                None => format!("{} (not in the dump)", f.text),
            };
            return self.hole(why);
        }
        let name = self.refer_in(f, m, cx);
        let Some(sig) = self.sig(f) else {
            return self.apply_plain(Ex::name(name), None, args, cx, m);
        };
        if self.current_data.borrow().as_ref() == Some(f) {
            // inside its own declaration the sort takes no level arguments: each must be the
            // declaration's own level parameter (the parameters are the first locals there).
            // (Left out, 'd : D lzero → D ℓ' would be 'd : D → D'.)
            // (A level that is an index is a hole in the declaration's head: decl.rs data_decl.)
            let pars = match self.entry(f).map(|e| &e.defn) {
                Some(Defn::Data { pars, .. }) => *pars,
                _ => usize::MAX,
            };
            let mut s = (*sig).clone();
            for (k, b) in s.binders.iter_mut().enumerate() {
                if b.slot == Slot::Level {
                    let own = matches!(args.get(k).map(|a| &*a.value),
                        Some(Term::Var(x, on)) if on.is_empty() && x + k + 1 == cx.locals.len());
                    if k < pars && !own {
                        return self.hole(format!(
                            "{} stands inside its own declaration at other universe levels than its own level parameters in their order: antt's data types take no level argument there",
                            f.text
                        ));
                    }
                    b.slot = Slot::Dropped;
                }
            }
            return self.apply_sig(Ex::name(name), &s, 0, args, cx, m);
        }
        self.apply_sig(Ex::name(name), &sig, 0, args, cx, m)
    }

    /// Apply according to a signature, starting at binder 'from' (data constructors skip
    /// their parameters).
    pub fn apply_sig(
        &self,
        head: Ex,
        sig: &super::sig::Sig,
        from: usize,
        args: &[Arg<Rc<Term>>],
        cx: &mut Cx,
        m: &str,
    ) -> Ex {
        let nlev = sig
            .binders
            .iter()
            .skip(from)
            .filter(|b| b.slot == Slot::Level)
            .count();
        let mut levels: Vec<Lvl> = Vec::new();
        let mut level_fail = false;
        let mut rest: Vec<EArg> = Vec::new();
        let mut e: Option<Ex> = None; // set once an interval filler has been applied
        let mut k = from;
        let mut i = 0;
        // the arguments as later binders' types see them: a folded λ by its name (fold.rs)
        let mut iargs: Vec<Arg<Rc<Term>>> = args.to_vec();
        while i < args.len() {
            let a = &args[i];
            if let Some(cur) = e.take() {
                // past a filler: no signature information any more
                let tail = self.apply_plain(cur, None, &args[i..], cx, m);
                return finish(head_unused(), tail);
            }
            match sig.binders.get(k) {
                Some(b) => match b.slot {
                    Slot::Level => match self.level(&a.value, cx) {
                        Some(l) => levels.push(l),
                        None => level_fail = true,
                    },
                    Slot::Dropped => {}
                    Slot::Implicit => {
                        if !matches!(&*a.value, Term::Unknown) {
                            let bty = inst_binder(&b.ty, from, &iargs[..i]);
                            let (ex, rep) = self.eta_arg_f(&bty, &a.value, cx, m, from == 0);
                            if let Some(r) = rep {
                                iargs[i].value = r;
                            }
                            rest.push(EArg::Imp(imp_name(&b.name), ex));
                        }
                    }
                    Slot::Explicit => {
                        if let Some(it) = self.interval(&a.value, cx)
                            && it.atomic().is_none()
                        {
                            let partial = assemble(
                                &head,
                                nlev,
                                &mut levels,
                                level_fail,
                                std::mem::take(&mut rest),
                            );
                            // dependent iff a later binder or the result mentions this one
                            let n = sig.binders.len();
                            let dep = sig
                                .binders
                                .iter()
                                .enumerate()
                                .skip(k + 1)
                                .any(|(j, bj)| bj.ty.mentions(j - 1 - k))
                                || sig.result.mentions(n - 1 - k);
                            e = Some(if dep {
                                match self.dep_filler_of_def(
                                    partial,
                                    sig,
                                    k,
                                    from,
                                    &iargs[..i],
                                    &args[i + 1..],
                                    &it,
                                    cx,
                                    m,
                                ) {
                                    Ok(filled) => return finish(head_unused(), filled),
                                    Err(why) => self.hole(format!(
                                        "a definition applied at an interval expression on which its type depends, {why}"
                                    )),
                                }
                            } else {
                                // the filler's type: the signature's result under the arguments
                                // so far, when this dimension is the last binder (the common
                                // shape: a definition into a path applied at '~ i'); the same
                                // placeholder and pretype rules as for variable heads
                                let ann = (k + 1 == n && from == 0)
                                    .then(|| {
                                        let mut sigma: Vec<Rc<Term>> = vec![Rc::new(Term::Unknown)];
                                        sigma.extend(
                                            iargs[..i].iter().rev().map(|a| a.value.clone()),
                                        );
                                        Rc::new(db::subst(&sig.result, 0, &sigma))
                                    })
                                    .and_then(|t| self.annotation_of(&t, cx, m));
                                self.at_interval_ann(partial, ann.as_ref(), &it, cx)
                            });
                        } else {
                            let bty = inst_binder(&b.ty, from, &iargs[..i]);
                            let (ex, rep) = self.eta_arg_f(&bty, &a.value, cx, m, from == 0);
                            if let Some(r) = rep {
                                iargs[i].value = r;
                            }
                            rest.push(EArg::Ex(ex));
                        }
                    }
                },
                None => {
                    // beyond the syntactic Π-spine: explicit, fillers for interval shapes; the
                    // type there is the result instantiated at the arguments so far
                    let partial = assemble(
                        &head,
                        nlev,
                        &mut levels,
                        level_fail,
                        std::mem::take(&mut rest),
                    );
                    let ty = if k == sig.binders.len() && from == 0 {
                        let sigma: Vec<Rc<Term>> =
                            iargs[..i].iter().rev().map(|a| a.value.clone()).collect();
                        Some(Rc::new(db::subst(&sig.result, 0, &sigma)))
                    } else {
                        None
                    };
                    let tail = self.apply_plain(partial, ty, &args[i..], cx, m);
                    return tail;
                }
            }
            k += 1;
            i += 1;
        }
        if let Some(cur) = e {
            return cur;
        }
        let out = assemble(&head, nlev, &mut levels, level_fail, rest);
        // under-applied: the remaining type, for η-expansion of leading interval binders
        if k < sig.binders.len()
            && sig.binders[k].slot == Slot::Explicit
            && is_def(&sig.binders[k].ty, INTERVAL)
        {
            let mut ty: Term = (*sig.result).clone();
            for b in sig.binders[k..].iter().rev() {
                ty = Term::Pi(vis(b.ty.clone()), b.name.clone(), Rc::new(ty));
            }
            // instantiate the consumed binders
            let sigma: Vec<Rc<Term>> = args.iter().rev().map(|a| a.value.clone()).collect();
            let ty = if sigma.len() == k - from && from == 0 {
                db::subst(&ty, 0, &sigma)
