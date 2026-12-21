// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Interval expressions, cofibrations, systems and the Kan-operation idioms.

use super::Emitter;
use super::cx::{Cx, LocalKind};
use crate::antt::{Cof, Dim, EArg, Ex, LamB};
use crate::syntax::{Pattern, Term, Visibility, db};
use std::rc::Rc;

pub const I0: &str = "Agda.Primitive.Cubical.i0";
pub const I1: &str = "Agda.Primitive.Cubical.i1";
pub const IMIN: &str = "Agda.Primitive.Cubical.primIMin";
pub const IMAX: &str = "Agda.Primitive.Cubical.primIMax";
pub const INEG: &str = "Agda.Primitive.Cubical.primINeg";
pub const POR: &str = "Agda.Primitive.Cubical.primPOr";
pub const EMPTY: &str = "Agda.Primitive.Cubical.isOneEmpty";
/// The cubical library's identity equivalence, which V has on its r = 1 side.
const ID_EQUIV: &str = "Cubical.Foundations.Equiv.Base.idEquiv";
/// The second projection of Agda's built-in Σ.
const SIGMA_SND: &str = "Agda.Builtin.Sigma.Σ.snd";

/// A face's value as translated, with the Agda term it was translated from (None for a value
/// the emitter wrote itself: a hole).
pub type Sourced = (Ex, Option<Rc<Term>>);

/// A De Morgan interval expression.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ITm {
    Zero,
    One,
    Var(String),
    Neg(Box<ITm>),
    Min(Box<ITm>, Box<ITm>),
    Max(Box<ITm>, Box<ITm>),
}

impl ITm {
    pub fn atomic(&self) -> Option<Dim> {
        match self {
            ITm::Zero => Some(Dim::Zero),
            ITm::One => Some(Dim::One),
            ITm::Var(v) => Some(Dim::Var(v.clone())),
            _ => None,
        }
    }
}

/// The cofibration 'e = 1'.
pub fn cof1(e: &ITm) -> Cof {
    match e {
        ITm::Zero => Cof::bot(),
        ITm::One => Cof::top(),
        ITm::Var(v) => Cof::Eq(Dim::Var(v.clone()), Dim::One),
        ITm::Neg(e) => cof0(e),
        ITm::Max(a, b) => Cof::or(cof1(a), cof1(b)),
        ITm::Min(a, b) => Cof::and(cof1(a), cof1(b)),
    }
}

/// The cofibration 'e = 0'.
pub fn cof0(e: &ITm) -> Cof {
    match e {
        ITm::Zero => Cof::top(),
        ITm::One => Cof::bot(),
        ITm::Var(v) => Cof::Eq(Dim::Var(v.clone()), Dim::Zero),
        ITm::Neg(e) => cof1(e),
        ITm::Max(a, b) => Cof::and(cof0(a), cof0(b)),
        ITm::Min(a, b) => Cof::or(cof0(a), cof0(b)),
    }
}

impl ITm {
    /// Agda's constant simplifications: i0 ∧ r = i0, i1 ∧ r = r, i0 ∨ r = r, i1 ∨ r = i1,
    /// ~ i0 = i1, ~ i1 = i0, ~ ~ r = r, and De Morgan's laws pushing ~ inward (as Agda's primINeg
    /// reduces), so negation stands only on variables.
    pub fn simplify(self) -> ITm {
        match self {
            ITm::Neg(e) => match e.simplify() {
                ITm::Zero => ITm::One,
                ITm::One => ITm::Zero,
                ITm::Neg(inner) => *inner,
                ITm::Min(a, b) => ITm::Max(Box::new(ITm::Neg(a)), Box::new(ITm::Neg(b))).simplify(),
                ITm::Max(a, b) => ITm::Min(Box::new(ITm::Neg(a)), Box::new(ITm::Neg(b))).simplify(),
                other => ITm::Neg(Box::new(other)),
            },
            ITm::Min(a, b) => match (a.simplify(), b.simplify()) {
                (ITm::Zero, _) | (_, ITm::Zero) => ITm::Zero,
                (ITm::One, x) | (x, ITm::One) => x,
                (x, y) => ITm::Min(Box::new(x), Box::new(y)),
            },
            ITm::Max(a, b) => match (a.simplify(), b.simplify()) {
                (ITm::One, _) | (_, ITm::One) => ITm::One,
                (ITm::Zero, x) | (x, ITm::Zero) => x,
                (x, y) => ITm::Max(Box::new(x), Box::new(y)),
            },
            other => other,
        }
    }
}

impl ITm {
    /// The variables the expression mentions, in order of first occurrence.
    pub fn vars(&self) -> Vec<String> {
        fn go(e: &ITm, out: &mut Vec<String>) {
            match e {
                ITm::Zero | ITm::One => {}
                ITm::Var(v) => {
                    if !out.contains(v) {
                        out.push(v.clone())
                    }
                }
                ITm::Neg(a) => go(a, out),
                ITm::Min(a, b) | ITm::Max(a, b) => {
                    go(a, out);
                    go(b, out)
                }
            }
        }
        let mut out = Vec::new();
        go(self, &mut out);
        out
    }

    /// The expression at v := 0 (one = false) or v := 1, simplified.
    pub fn restrict(&self, v: &str, one: bool) -> ITm {
        fn go(e: &ITm, v: &str, one: bool) -> ITm {
            match e {
                ITm::Var(w) if w == v => {
                    if one {
                        ITm::One
                    } else {
                        ITm::Zero
                    }
                }
                ITm::Zero | ITm::One | ITm::Var(_) => e.clone(),
                ITm::Neg(a) => ITm::Neg(Box::new(go(a, v, one))),
                ITm::Min(a, b) => ITm::Min(Box::new(go(a, v, one)), Box::new(go(b, v, one))),
                ITm::Max(a, b) => ITm::Max(Box::new(go(a, v, one)), Box::new(go(b, v, one))),
            }
        }
        go(self, v, one).simplify()
    }

    /// One of the shapes the one-variable fillers render directly with every face strict: an
    /// atom, ~ x, and x ∧ y, x ∨ y over any two atoms (x ∧ x included: meet L x x is strict on
    /// its faces too).
    fn primitive(&self) -> bool {
        match self {
            ITm::Zero | ITm::One | ITm::Var(_) => true,
            ITm::Neg(a) => a.atomic().is_some(),
            ITm::Min(a, b) | ITm::Max(a, b) => a.atomic().is_some() && b.atomic().is_some(),
        }
    }
}

/// One of Core.Everything's four named two-variable fillers: its name, its dependent variant
/// (over a line of types) and its stage-a contraction (the same hcom stopped at a).
#[derive(Clone, Copy)]
struct NamedSquare {
    name: &'static str,
    dep: &'static str,
    staged: &'static str,
}

const MEET_N: NamedSquare = NamedSquare {
    name: "meet_n",
    dep: "meet_np",
    staged: "meet_ns",
};
const MEET_NN: NamedSquare = NamedSquare {
    name: "meet_nn",
    dep: "meet_nnp",
    staged: "meet_nns",
};
const JOIN_N: NamedSquare = NamedSquare {
    name: "join_n",
    dep: "join_np",
    staged: "join_ns",
};
const JOIN_NN: NamedSquare = NamedSquare {
    name: "join_nn",
    dep: "join_nnp",
    staged: "join_nns",
};

/// The named filler for ~x ∧ y, ~x ∧ ~y, ~x ∨ y, ~x ∨ ~y (either way round), with its first
/// (the negated, or first negated) variable and its second.
fn named_square(e: &ITm) -> Option<(NamedSquare, String, String)> {
    let neg_var = |t: &ITm| match t {
        ITm::Neg(a) => match &**a {
            ITm::Var(v) => Some(v.clone()),
            _ => None,
        },
        _ => None,
    };
    let var = |t: &ITm| match t {
        ITm::Var(v) => Some(v.clone()),
        _ => None,
    };
    let (min, a, b) = match e {
        ITm::Min(a, b) => (true, &**a, &**b),
        ITm::Max(a, b) => (false, &**a, &**b),
        _ => return None,
    };
    let one_neg = if min { MEET_N } else { JOIN_N };
    let two_neg = if min { MEET_NN } else { JOIN_NN };
    let (sq, x, y) = match (neg_var(a), var(b), var(a), neg_var(b)) {
        (Some(x), Some(y), _, _) => (one_neg, x, y),
        (_, _, Some(y), Some(x)) => (one_neg, x, y),
        _ => match (neg_var(a), neg_var(b)) {
            (Some(x), Some(y)) => (two_neg, x, y),
            _ => return None,
        },
    };
    (x != y).then_some((sq, x, y))
}

impl Emitter<'_> {
    /// Does 'f' have face clauses (i0/i1 patterns)? Such functions are inlined, never emitted.
    pub fn is_face_function(&self, f: &crate::syntax::QName) -> bool {
        let Some(crate::syntax::Defn::Function(clauses)) = self.entry(f).map(|e| &e.defn) else {
            return false;
        };
        clauses.iter().any(|c| {
            c.pats.iter().any(|p| matches!(&p.value, Pattern::Con(c, ps) if ps.is_empty() && (c.is(I0) || c.is(I1))))
        })
    }

    /// Read a term of Agda type I as an interval expression (simplified).
    pub fn interval(&self, t: &Term, cx: &Cx) -> Option<ITm> {
        self.interval_raw(t, cx).map(ITm::simplify)
    }

    /// Read a term of Agda type I as an interval expression.
    /// A function whose result type is the interval (φ i = i ∨ ~ i helpers): antt has no
    /// interval-valued functions, so its single all-variable clause is inlined at each use.
    pub fn is_interval_function(&self, f: &crate::syntax::QName) -> bool {
        let Some(e) = self.entry(f) else { return false };
        let mut ty: &Term = &e.ty;
        while let Term::Pi(_, _, b) = ty {
            ty = b;
        }
        super::sig::is_def(ty, super::sig::INTERVAL)
            && matches!(&e.defn, crate::syntax::Defn::Function(cs) if cs.len() == 1
                && cs[0].body.is_some()
                && cs[0].pats.iter().all(|p| matches!(p.value, Pattern::Var(_))))
    }

    /// A function whose result type is Level (the library's 'ℓ' : Level ; ℓ' = _' idiom for
    /// naming an inferred level, or 'ℓ* = ℓ-maxList (…)'): antt has no Level-valued
    /// definitions, so it is read as a level expression where used (Emitter::level) and not
    /// emitted as a declaration.
    pub fn is_level_function(&self, f: &crate::syntax::QName) -> bool {
        let Some(e) = self.entry(f) else { return false };
        let mut ty: &Term = &e.ty;
        while let Term::Pi(_, _, b) = ty {
            ty = b;
        }
        super::sig::is_def(ty, super::sig::LEVEL)
            && matches!(&e.defn, crate::syntax::Defn::Function(_))
            && !super::term::is_builtin(f)
    }

    fn interval_raw(&self, t: &Term, cx: &Cx) -> Option<ITm> {
        match t {
            Term::Def(f, args) if self.is_interval_function(f) => {
                let crate::syntax::Defn::Function(cs) = &self.entry(f)?.defn else {
                    return None;
                };
                let cl = &cs[0];
                if args.len() < cl.pats.len() {
                    return None;
                }
                let n = cl.tel.len();
                let mut sigma: Vec<Rc<Term>> = (0..n).map(|_| Rc::new(Term::Unknown)).collect();
                for (p, a) in cl.pats.iter().zip(args) {
                    if let Pattern::Var(x) = p.value
                        && x < n
                    {
                        sigma[x] = a.value.clone();
                    }
                }
                let body = db::subst(cl.body.as_ref()?, 0, &sigma);
                self.interval_raw(&body, cx)
            }
            Term::Var(x, args) if args.is_empty() => match &cx.lookup(*x)?.kind {
                LocalKind::Dim | LocalKind::Term(_) => Some(ITm::Var(cx.lookup(*x)?.name.clone())),
                _ => None,
            },
            Term::Con(c, args) if args.is_empty() && c.is(I0) => Some(ITm::Zero),
            Term::Con(c, args) if args.is_empty() && c.is(I1) => Some(ITm::One),
            Term::Def(f, args) if f.is(INEG) && args.len() == 1 => {
                Some(ITm::Neg(Box::new(self.interval_raw(&args[0].value, cx)?)))
            }
            Term::Def(f, args) if (f.is(IMIN) || f.is(IMAX)) && args.len() == 2 => {
                let a = Box::new(self.interval_raw(&args[0].value, cx)?);
                let b = Box::new(self.interval_raw(&args[1].value, cx)?);
                Some(if f.is(IMIN) {
                    ITm::Min(a, b)
                } else {
                    ITm::Max(a, b)
                })
            }
            _ => None,
        }
    }

    /// A term in cofibration position.
    pub fn cof(&self, t: &Term, cx: &Cx) -> Option<Cof> {
        self.interval(t, cx).map(|e| cof1(&e))
    }

    /// As 'at_interval', for a line whose type 'fam' (a line of types, as an antt expression
    /// 'λ i. A i' or anything of type 𝕀 → Type) varies: through rev_p/meet_p/join_p and, for
    /// the four named two-variable shapes, meet_np/meet_nnp/join_np/join_nnp; other shapes are holes.
    pub fn at_interval_dep(&self, line: Ex, fam: Ex, e: &ITm, cx: &mut Cx) -> Ex {
        if let Some(d) = e.atomic() {
            return Ex::apply(line, [Ex::Dim(d)]);
        }
        if let Some(c) = constant_line(&line) {
            return c;
        }
        let eta = |l: &Ex, cx: &mut Cx| -> Ex { self.eta_line(l, cx) };
        match e {
            ITm::Neg(inner) if inner.atomic().is_some() => {
                let r = Ex::apply(
                    self.support_ex("rev_p", cx),
                    [eta(&fam, cx), eta(&line, cx)],
                );
                Ex::apply(r, [Ex::Dim(inner.atomic().unwrap())])
            }
            ITm::Min(a, b) | ITm::Max(a, b) if a.atomic().is_some() && b.atomic().is_some() => {
                let op = if matches!(e, ITm::Min(..)) {
                    "meet_p"
                } else {
                    "join_p"
                };
                let sq = Ex::apply(self.support_ex(op, cx), [eta(&fam, cx), eta(&line, cx)]);
                Ex::apply(
                    sq,
                    [Ex::Dim(a.atomic().unwrap()), Ex::Dim(b.atomic().unwrap())],
                )
            }
            _ if let Some((sq, x, y)) = named_square(e) => {
                // (as 'square', over a line of types: Core.Everything's meet_np etc.)
                let sq = Ex::apply(self.support_ex(sq.dep, cx), [eta(&fam, cx), eta(&line, cx)]);
                Ex::apply(sq, [Ex::Dim(Dim::Var(x)), Ex::Dim(Dim::Var(y))])
            }
            _ => self.hole("a dependent line applied to a nested interval expression"),
        }
    }

    /// Apply a line (an antt expression denoting a function of one dimension) at an interval
    /// expression, through the strict-boundary fillers for the non-atomic shapes:
    /// L (~ x) = rev L x;  L (a ∧ b) = meet L a b;  L (a ∨ b) = join L a b; every other shape,
    /// in any number of variables, through 'square'.
    pub fn at_interval(&self, line: Ex, e: &ITm, cx: &mut Cx) -> Ex {
        self.at_interval_ann(line, None, e, cx)
    }

    /// As 'at_interval', giving the fillers their type argument '{A = ty}' when it is known —
    /// needed when the line's body does not synthesize (a constructor: 'rev (λ k. push a k) i'
    /// leaves rev's implicit A undetermined, and antt never infers a constructor's type).
    pub fn at_interval_ann(&self, line: Ex, ann: Option<&Ex>, e: &ITm, cx: &mut Cx) -> Ex {
        if let Some(d) = e.atomic() {
            return at_point(&line, d);
        }
        // a line that does not mention its variable is constant: Agda's refl (~ i), refl (i ∧ j)
        // reduce to the point, and so must the translation (a filler of a constant line is a
        // stuck composition in antt, not the point)
        if let Some(c) = constant_line(&line) {
            return c;
        }
        // an expression the one-variable fillers would only render by composition ('rev (λ l.
        // meet L l j) i' for L (~ i ∧ j)) — which leaves the inner variables' faces as
        // compositions of constant lines, not the points Agda has there — gets one filler with
        // every face strict instead (Core.Everything meet_n etc., or the same construction
        // inline): 'square'
        if let Some(sq) = self.square(&line, ann, e, cx) {
            return sq;
        }
        // the primitive shapes: ~ x, x ∧ y, x ∨ y over atoms
        let lam = self.eta_line(&line, cx);
        match e {
            ITm::Neg(inner) => {
                let r = Ex::app(self.support_ex("rev", cx), filler_args(ann, lam));
                at_point(
                    &r,
                    inner.atomic().expect("square renders a negated compound"),
                )
            }
            ITm::Min(a, b) | ITm::Max(a, b) => {
                let op = if matches!(e, ITm::Min(..)) {
                    "meet"
                } else {
                    "join"
                };
                let sq = Ex::app(self.support_ex(op, cx), filler_args(ann, lam));
                let (Some(da), Some(dbb)) = (a.atomic(), b.atomic()) else {
                    unreachable!("square renders every compound operand")
                };
                Ex::apply(sq, [Ex::Dim(da), Ex::Dim(dbb)])
            }
            _ => unreachable!("atomic handled above"),
        }
    }

    /// A line at an interval expression that is not a primitive shape (x, ~ x, x ∧ y, x ∨ y):
    /// ONE composition along a fresh direction 'a' from L 0, with a tube per face x = ε that
    /// contracts that face's own rendering to L 0 ('contraction') — so that every face of the
    /// result is, by hcom's tube law, exactly what this module renders for the restricted
    /// expression, and adjacent tubes agree on their shared edge because both restrict there
    /// to the contraction of the same doubly-restricted expression (De Morgan normalization by
    /// 'restrict' is confluent and each normal form has one rendering). The four common
    /// two-variable shapes are Core.Everything's meet_n / meet_nn / join_n / join_nn (L written
    /// once); every other shape, in two variables or more, is spelled out. None for the
    /// primitive shapes (today's rev/meet/join, unchanged).
    fn square(&self, line: &Ex, ann: Option<&Ex>, e: &ITm, cx: &mut Cx) -> Option<Ex> {
        if e.primitive() {
            return None;
        }
        // the fillers take the line as a one-binder λ; its points (L 0, L a) are taken from
        // the line as given, β-reduced when that is a λ (antt does not infer a λ in head position)
        let lam = self.eta_line(line, cx);
        if let Some((sq, x, y)) = named_square(e) {
            let sq = Ex::app(self.support_ex(sq.name, cx), filler_args(ann, lam));
            return Some(Ex::apply(sq, [Ex::Dim(Dim::Var(x)), Ex::Dim(Dim::Var(y))]));
        }
        Some(self.filled(line, &lam, ann, e, Dim::One, cx))
    }

    /// 'square' spelled out: hcom 0 → 'to' from L 0 with one contraction tube per face of 'e'
    /// (which see). 'to' is 1 for the square itself, a stage variable for a contraction.
    fn filled(&self, line: &Ex, lam: &Ex, ann: Option<&Ex>, e: &ITm, to: Dim, cx: &mut Cx) -> Ex {
        let a = cx.bind("a", LocalKind::Dim);
        let mut tubes: Vec<(Cof, String, Ex)> = Vec::new();
        for v in &e.vars() {
            for one in [false, true] {
                let face = e.restrict(v, one);
                let tube = self.contraction(line, lam, ann, &face, &a, cx);
                let d = if one { Dim::One } else { Dim::Zero };
                tubes.push((Cof::Eq(Dim::Var(v.clone()), d), a.clone(), tube));
            }
        }
        cx.pop(1);
        Ex::Hcom(Dim::Zero, to, Box::new(at_point(line, Dim::Zero)), tubes)
    }

    /// The tube of 'square' for a face whose restricted expression is 'e': a line in the fresh
    /// dimension 'a' from L 0 to e's rendering whose own face at each x = ε is, again, the
    /// contraction of e[x := ε]'s rendering (the property that makes adjacent tubes of
    /// 'filled' agree). Per rendering:
    ///   0 ↦ L 0;  1 ↦ L a;  y ↦ meet L y a;  ~ y ↦ rev_f L y a;
    ///   y ∧ z (Core's meet) ↦ kmeet L y z a;  y ∨ z (Core's join) ↦ kjoin L y z a — meet and
    ///   join run to stage a would NOT do: meet's y = 1 face at stage a is conn L a z, not
    ///   meet L z a, so Core.Everything gives each a contraction with exactly these faces;
    ///   the four named squares ↦ the same hcom run to a (Core's meet_ns, meet_nns, join_ns,
    ///   join_nns);  anything else ↦ its own 'filled', stopped at stage a (its tubes are these
    ///   contractions one variable down, so its faces are right by construction).
    fn contraction(
        &self,
        line: &Ex,
        lam: &Ex,
        ann: Option<&Ex>,
        e: &ITm,
        a: &str,
        cx: &mut Cx,
    ) -> Ex {
        let dim_a = Dim::Var(a.to_string());
        let named = |cx: &Cx, name: &'static str, dims: Vec<Dim>| -> Ex {
            let f = Ex::app(self.support_ex(name, cx), filler_args(ann, lam.clone()));
            Ex::apply(f, dims.into_iter().map(Ex::Dim))
        };
        match e {
            ITm::Zero => at_point(line, Dim::Zero),
            ITm::One => at_point(line, dim_a),
            ITm::Var(y) => named(cx, "meet", vec![Dim::Var(y.clone()), dim_a]),
            ITm::Neg(inner) if let ITm::Var(y) = &**inner => {
                named(cx, "rev_f", vec![Dim::Var(y.clone()), dim_a])
            }
            ITm::Min(p, q) | ITm::Max(p, q) if let (ITm::Var(y), ITm::Var(z)) = (&**p, &**q) => {
                let name = if matches!(e, ITm::Min(..)) {
                    "kmeet"
                } else {
                    "kjoin"
                };
                named(
                    cx,
                    name,
                    vec![Dim::Var(y.clone()), Dim::Var(z.clone()), dim_a],
                )
            }
            _ if let Some((sq, x, y)) = named_square(e) => {
                named(cx, sq.staged, vec![Dim::Var(x), Dim::Var(y), dim_a])
            }
            _ => self.filled(line, lam, ann, e, dim_a, cx),
        }
    }

    /// A line as a one-binder λ (η-expanded when it is not one already).
    fn eta_line(&self, l: &Ex, cx: &mut Cx) -> Ex {
        if let Ex::Lam(bs, _) = l
            && bs.len() == 1
        {
            return l.clone();
        }
        let k = cx.bind("k", LocalKind::Dim);
        let body = Ex::apply(l.clone(), [Ex::Dim(Dim::Var(k.clone()))]);
        cx.pop(1);
        Ex::lam(vec![LamB::Plain(k)], body)
    }

    /// The faces of a partial element: a list of (cofibration, term). 'default' is the
    /// cofibration the context says the element is defined on, used when the term is opaque
    /// (a variable, an unrecognized shape). A face that cannot hold is left out, so there may be
    /// fewer than Agda wrote, or none: Agda leaves 'i1 = i0' in elaborated implicit arguments, and
    /// antt refuses text under such a face (docs/kernel/cubical.md "Dead positions").
    pub fn faces(
        &self,
        t: &Term,
        default: Option<Cof>,
        cx: &mut Cx,
        m: &str,
    ) -> Option<Vec<(Cof, Ex)>> {
        let faces = self.sourced_faces(t, default, cx, m)?;
        Some(faces.into_iter().map(|(c, (e, _))| (c, e)).collect())
    }

    /// As 'faces', each value with the Agda term it was translated from (the term stands in
    /// the face's own context, which may bind a proof more than 'cx' does: look at its global
    /// names only). A face the emitter wrote itself, a hole, carries no term.
    pub fn sourced_faces(
        &self,
        t: &Term,
        default: Option<Cof>,
        cx: &mut Cx,
        m: &str,
    ) -> Option<Vec<(Cof, Sourced)>> {
        // (fold.rs) whatever is rendered from here on stands under a face
        self.fold.borrow_mut().under_face += 1;
        let out = self.faces_inner(t, default, cx, m);
        self.fold.borrow_mut().under_face -= 1;
        out
    }

    fn faces_inner(
        &self,
        t: &Term,
        default: Option<Cof>,
        cx: &mut Cx,
        m: &str,
    ) -> Option<Vec<(Cof, Sourced)>> {
        let translated =
            |t: &Term, cx: &mut Cx| -> Sourced { (self.term(t, cx, m), Some(Rc::new(t.clone()))) };
        // (a face that cannot hold is dropped BEFORE its value is translated: otherwise a hole in that
        // value is reported though the text has none)
        let each = |parts: Vec<(Cof, Term)>, cx: &mut Cx| -> Vec<(Cof, Sourced)> {
            (parts.into_iter().filter(|(c, _)| !c.is_bot()))
                .map(|(c, t)| (c, translated(&t, cx)))
                .collect()
        };
        let one = |c: Cof, t: &Term, cx: &mut Cx| each(vec![(c, t.clone())], cx);
        match t {
            Term::Def(f, args) if f.is(EMPTY) => Some(Vec::new()),
            Term::Def(f, args) if f.is(POR) && args.len() >= 6 => {
                // primPOr {ℓ} i j {A} u v
                let ci = self.cof(&args[1].value, cx);
                let cj = self.cof(&args[2].value, cx);
                let mut out = self.sourced_faces(&args[4].value, ci, cx, m)?;
                out.extend(self.sourced_faces(&args[5].value, cj, cx, m)?);
                Some(out)
            }
            Term::Def(f, args) => {
                if let Some(parts) = self.system_faces_terms(f, args, cx) {
                    return Some(each(parts, cx));
                }
                let default = default?;
                if self.is_face_function(f) && !default.is_bot() {
                    return Some(vec![(
                        default,
                        (
                            self.hole(format!(
                                "the system {} applied in a shape that could not be inlined",
                                f.text
                            )),
                            None,
                        ),
                    )]);
                }
                Some(one(default, t, cx))
            }
            // Agda's 'λ { _ → u }' / 'λ { (φ = i1) → u }': a pattern λ whose one clause binds
            // just the proof — the same partial element as 'λ o → u'
            Term::PatLam(clauses, pargs)
                if pargs.is_empty()
                    && let [cl] = clauses.as_slice()
                    && let Some(body) = &cl.body
                    && cl.pats.len() == 1
                    && cl.tel.len() <= 1 =>
            {
                for b in &cl.tel {
                    cx.push(b.name.clone(), LocalKind::Proof);
                }
                let out = match self.split_on_system(body, cx) {
                    Some(parts) => Some(each(parts, cx)),
                    None => default.map(|d| one(d, body, cx)),
                };
                cx.pop(cl.tel.len());
                out
            }
            // λ o → e : a partial element that binds the proof (which antt never names). If e
            // passes the proof to a system (λ o → Te o .snd, as Glue's arguments do), split e
            // over that system's faces; otherwise one face on the ambient cofibration.
            Term::Lam(_, _, body) => {
                cx.push("proof".into(), LocalKind::Proof);
                let out = match self.split_on_system(body, cx) {
                    Some(parts) => Some(each(parts, cx)),
                    None => default.map(|d| one(d, body, cx)),
                };
                cx.pop(1);
                out
            }
            _ => Some(one(default?, t, cx)),
        }
    }

    /// A term mentioning a system application (a face function applied) somewhere along its
    /// spine of arguments: the term under each of that system's faces, with the application
    /// replaced by the face's value. None if no system is found.
    fn split_on_system(&self, t: &Term, cx: &mut Cx) -> Option<Vec<(Cof, Term)>> {
        use crate::syntax::Arg;
        match t {
            Term::Def(f, args) if self.is_face_function(f) => self.system_faces_terms(f, args, cx),
            Term::Def(_, args) | Term::Var(_, args) | Term::Con(_, args) => {
                for (k, a) in args.iter().enumerate() {
                    if let Some(parts) = self.split_on_system(&a.value, cx) {
                        let rebuild = |v: Term| -> Term {
                            let mut args2 = args.clone();
                            args2[k] = Arg {
                                info: a.info,
                                value: Rc::new(v),
                            };
                            match t {
                                Term::Def(f, _) => Term::Def(f.clone(), args2),
                                Term::Var(x, _) => Term::Var(*x, args2),
                                Term::Con(c, _) => Term::Con(c.clone(), args2),
                                _ => unreachable!(),
                            }
                        };
                        return Some(parts.into_iter().map(|(c, v)| (c, rebuild(v))).collect());
                    }
                }
                None
            }
            _ => None,
        }
    }

    /// If 'f' is defined by face clauses (patterns i0/i1 on interval arguments, the shape of a
    /// lifted system λ{ (i = i0) → … } or of Prelude's doubleComp-faces), the faces of 'f args',
    /// their values as Agda terms (substituted, β-reduced).
    pub fn system_faces_terms(
        &self,
        f: &crate::syntax::QName,
        args: &[crate::syntax::Arg<Rc<Term>>],
        cx: &mut Cx,
    ) -> Option<Vec<(Cof, Term)>> {
        let crate::syntax::Defn::Function(clauses) = &self.entry(f)?.defn else {
            return None;
