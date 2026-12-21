// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A small abstract syntax for the antt surface text the emitter writes, with a printer that
//! decides parentheses. Applications are printed prefix (operators as their full names, e.g.
//! '◌∙◌ p q'), which is always unambiguous; infix printing from the dumped fixities can come
//! later.

use std::fmt::Write;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Dim {
    Zero,
    One,
    Var(String),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Cof {
    Eq(Dim, Dim),
    And(Box<Cof>, Box<Cof>),
    Or(Box<Cof>, Box<Cof>),
}

impl Cof {
    pub fn top() -> Cof {
        Cof::Eq(Dim::Zero, Dim::Zero)
    }
    pub fn bot() -> Cof {
        Cof::Eq(Dim::Zero, Dim::One)
    }
    pub fn and(a: Cof, b: Cof) -> Cof {
        Cof::And(Box::new(a), Box::new(b))
    }
    pub fn or(a: Cof, b: Cof) -> Cof {
        Cof::Or(Box::new(a), Box::new(b))
    }
    /// Syntactically the true cofibration (as 'top' builds it, or r = r).
    pub fn is_top(&self) -> bool {
        matches!(self, Cof::Eq(a, b) if a == b)
    }
    /// Syntactically a false cofibration: 0 = 1, 1 = 0, a conjunction with such a side, a
    /// disjunction of two.
    pub fn is_bot(&self) -> bool {
        match self {
            Cof::Eq(a, b) => matches!((a, b), (Dim::Zero, Dim::One) | (Dim::One, Dim::Zero)),
            Cof::And(a, b) => a.is_bot() || b.is_bot(),
            Cof::Or(a, b) => a.is_bot() && b.is_bot(),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Lvl {
    Var(String),
    Lit(u64),
    /// l + n
    Plus(Box<Lvl>, u64),
    Max(Box<Lvl>, Box<Lvl>),
}

#[derive(Clone, Debug)]
pub enum EArg {
    Ex(Ex),
    /// {x = e}
    Imp(String, Ex),
    /// {l1, l2}
    Lvls(Vec<Lvl>),
    /// .f / .0
    Proj(String),
}

#[derive(Clone, Debug)]
pub enum LamB {
    Plain(String),
}

#[derive(Clone, Debug)]
pub struct PiB {
    /// empty = a non-dependent domain 'A ->'
    pub names: Vec<String>,
    pub ty: Ex,
    pub implicit: bool,
}

#[derive(Clone, Debug)]
pub enum Ex {
    Name(String),
    /// printed '?'; the text travels in a comment the declaration printer writes
    Hole(String),
    Under,
    App(Box<Ex>, Vec<EArg>),
    Lam(Vec<LamB>, Box<Ex>),
    Pi(Vec<PiB>, Box<Ex>),
    /// (a : A) × (b : B) × C ; a binder named "_" prints as a bare domain
    Sg(Vec<(String, Ex)>, Box<Ex>),
    Type(Lvl),
    I,
    Dim(Dim),
    Tuple(Vec<Ex>),
    Record(Vec<(String, Ex)>),
    /// (i j : I) -> A [ sys ]
    Ext(Vec<String>, Box<Ex>, Vec<(Cof, Ex)>),
    /// [ phi ] -> A
    Partial(Cof, Box<Ex>),
    /// A [ phi -> u | ... ]
    Sub(Box<Ex>, Vec<(Cof, Ex)>),
    Sys(Vec<(Cof, Ex)>),
    Coe(Dim, Dim, String, Box<Ex>, Box<Ex>),
    Hcom(Dim, Dim, Box<Ex>, Vec<(Cof, String, Ex)>),
    Com(Dim, Dim, String, Box<Ex>, Box<Ex>, Vec<(Cof, String, Ex)>),
    V(Dim, Box<Ex>, Box<Ex>, Box<Ex>),
    Vin(Dim, Box<Ex>, Box<Ex>),
    Vproj(Dim, Box<Ex>, Box<Ex>),
}

/// The name runs of a piece of antt text, cut as antt's lexer cuts them: what stands between
/// blanks and [`crate::names::DELIMITERS`].
/// Every name the text binds or mentions is a run; so are '=', 'λ', '[' and a field's, a module's
/// or a label's name, so a caller that takes every run for a name errs on the safe side.
pub fn name_runs(text: &str) -> impl Iterator<Item = &str> {
    text.split(|c: char| c.is_whitespace() || crate::names::DELIMITERS.contains(c))
        .filter(|t| !t.is_empty())
}

/// The names that a binder's text binds. A binder is one name, or a pattern: a pattern-matching
/// λ whose patterns cannot fail is printed 'λ (a , p). …' or 'λ (mk a {n = b}). …', the
/// pattern's text standing where the name would. Every name run of a pattern counts as bound,
/// a constructor's name among them: that errs on the safe side.
pub fn binder_names(binder: &str) -> impl Iterator<Item = &str> {
    name_runs(binder)
}

impl Ex {
    pub fn name(s: impl Into<String>) -> Ex {
        Ex::Name(s.into())
    }

    /// Does the expression mention the name free (conservatively: a rebinding counts as a
    /// mention)? Used to see that a line 'λ k. C' is constant.
    pub fn mentions(&self, n: &str) -> bool {
        // (a Name may carry packed text, "(elim x [ … ])", and a variable kept as a Dim is spelled as
        // text too, "(r).fst": scan the tokens)
        let text = |s: &str| {
            s.split(|c: char| c.is_whitespace() || "()[]{}|↦,;".contains(c))
                .any(|t| t == n || t.split('.').next_back() == Some(n))
        };
        let dim = |d: &Dim| matches!(d, Dim::Var(v) if text(v));
        let cof = |c: &Cof| {
            crate::antt::cof(c)
                .split(|ch: char| " ()=∧∨".contains(ch))
                .any(|t| t == n)
        };
        let faces = |fs: &[(Cof, Ex)]| fs.iter().any(|(c, e)| cof(c) || e.mentions(n));
        let tubes =
            |ts: &[(Cof, String, Ex)]| ts.iter().any(|(c, k, e)| cof(c) || k == n || e.mentions(n));
        match self {
            Ex::Name(s) => text(s),
            Ex::Hole(_) | Ex::Under | Ex::Type(_) | Ex::I => false,
            Ex::Dim(d) => dim(d),
            Ex::App(h, args) => {
                h.mentions(n)
                    || args.iter().any(|a| match a {
                        EArg::Ex(e) | EArg::Imp(_, e) => e.mentions(n),
                        EArg::Lvls(_) => false,
                        EArg::Proj(_) => false,
                    })
            }
            Ex::Lam(bs, b) => {
                bs.iter()
                    .any(|LamB::Plain(x)| binder_names(x).any(|t| t == n))
                    || b.mentions(n)
            }
            Ex::Pi(bs, b) => {
                bs.iter().any(|p| {
                    p.names.iter().any(|x| binder_names(x).any(|t| t == n)) || p.ty.mentions(n)
                }) || b.mentions(n)
            }
            Ex::Sg(bs, b) => {
                bs.iter()
                    .any(|(x, t)| binder_names(x).any(|w| w == n) || t.mentions(n))
                    || b.mentions(n)
            }
            Ex::Tuple(xs) => xs.iter().any(|e| e.mentions(n)),
            Ex::Record(fs) => fs.iter().any(|(_, e)| e.mentions(n)),
            Ex::Ext(ds, a, fs) => ds.iter().any(|d| d == n) || a.mentions(n) || faces(fs),
            Ex::Partial(c, a) => cof(c) || a.mentions(n),
            Ex::Sub(a, fs) => a.mentions(n) || faces(fs),
            Ex::Sys(fs) => faces(fs),
            Ex::Coe(r, s, k, a, e) => dim(r) || dim(s) || k == n || a.mentions(n) || e.mentions(n),
            Ex::Hcom(r, s, cap, ts) => dim(r) || dim(s) || cap.mentions(n) || tubes(ts),
            Ex::Com(r, s, k, a, cap, ts) => {
                dim(r) || dim(s) || k == n || a.mentions(n) || cap.mentions(n) || tubes(ts)
            }
            Ex::V(r, a, b, e) => dim(r) || a.mentions(n) || b.mentions(n) || e.mentions(n),
            Ex::Vin(r, a, b) | Ex::Vproj(r, a, b) => dim(r) || a.mentions(n) || b.mentions(n),
        }
    }

    /// This expression with the dimension variable 'k' replaced by 'd' — the β-reduct of
    /// '(λ k. self) d', which antt would not infer with the λ left in head position. None when
    /// the substitution cannot be done safely on this representation: a packed Name mentions
    /// 'k', or a binder inside would capture a variable 'd' (then the caller keeps the
    /// application). A binder that rebinds 'k' itself shadows it: nothing below is touched.
    pub fn subst_dim(&self, k: &str, d: &Dim) -> Option<Ex> {
        let captures = |x: &str| matches!(d, Dim::Var(v) if v == x);
        let dim = |x: &Dim| match x {
            Dim::Var(v) if v == k => d.clone(),
            other => other.clone(),
        };
        fn cof_subst(c: &Cof, f: &dyn Fn(&Dim) -> Dim) -> Cof {
            match c {
                Cof::Eq(a, b) => Cof::Eq(f(a), f(b)),
                Cof::And(a, b) => Cof::and(cof_subst(a, f), cof_subst(b, f)),
                Cof::Or(a, b) => Cof::or(cof_subst(a, f), cof_subst(b, f)),
            }
        }
        // (a face the substitution makes false is dropped with its body: antt refuses text under a
        // cofibration that cannot hold, docs/kernel/cubical.md "Dead positions")
        let faces = |fs: &[(Cof, Ex)]| -> Option<Vec<(Cof, Ex)>> {
            fs.iter()
                .map(|(c, e)| (cof_subst(c, &dim), e))
                .filter(|(c, _)| !c.is_bot())
                .map(|(c, e)| Some((c, e.subst_dim(k, d)?)))
                .collect()
        };
        let tubes = |ts: &[(Cof, String, Ex)]| -> Option<Vec<(Cof, String, Ex)>> {
            ts.iter()
                .map(|(c, x, e)| (cof_subst(c, &dim), x, e))
                .filter(|(c, _, _)| !c.is_bot())
                .map(|(c, x, e)| {
                    if x == k {
                        Some((c, x.clone(), e.clone()))
                    } else if captures(x) {
                        None
                    } else {
                        Some((c, x.clone(), e.subst_dim(k, d)?))
                    }
                })
                .collect()
        };
        Some(match self {
            Ex::Name(_) if self.mentions(k) => return None,
            Ex::Name(_) | Ex::Hole(_) | Ex::Under | Ex::Type(_) | Ex::I => self.clone(),
            Ex::Dim(x) => Ex::Dim(dim(x)),
            Ex::App(h, args) => Ex::App(
                Box::new(h.subst_dim(k, d)?),
                args.iter()
                    .map(|a| {
                        Some(match a {
                            EArg::Ex(e) => EArg::Ex(e.subst_dim(k, d)?),
                            EArg::Imp(n, e) => EArg::Imp(n.clone(), e.subst_dim(k, d)?),
                            other => other.clone(),
                        })
                    })
                    .collect::<Option<Vec<_>>>()?,
            ),
            Ex::Lam(bs, b) => {
                if bs
                    .iter()
                    .any(|LamB::Plain(x)| binder_names(x).any(|t| t == k))
                {
                    self.clone()
                } else if bs
                    .iter()
                    .any(|LamB::Plain(x)| binder_names(x).any(&captures))
                {
                    return None;
                } else {
                    Ex::Lam(bs.clone(), Box::new(b.subst_dim(k, d)?))
                }
            }
            Ex::Pi(bs, b) => {
                let mut out = Vec::new();
                let mut shadowed = false;
                for p in bs {
                    let ty = if shadowed {
                        p.ty.clone()
                    } else {
                        p.ty.subst_dim(k, d)?
                    };
                    if !shadowed && p.names.iter().any(|x| captures(x)) {
                        return None;
                    }
                    out.push(PiB {
                        names: p.names.clone(),
                        ty,
                        implicit: p.implicit,
                    });
                    if p.names.iter().any(|x| x == k) {
                        shadowed = true;
                    }
                }
                let b = if shadowed {
                    (**b).clone()
                } else {
                    b.subst_dim(k, d)?
                };
                Ex::Pi(out, Box::new(b))
            }
            Ex::Sg(bs, b) => {
                let mut out = Vec::new();
                let mut shadowed = false;
                for (x, t) in bs {
                    let t = if shadowed {
                        t.clone()
                    } else {
                        t.subst_dim(k, d)?
                    };
                    if !shadowed && captures(x) {
                        return None;
                    }
                    out.push((x.clone(), t));
                    if x == k {
                        shadowed = true;
                    }
                }
                let b = if shadowed {
                    (**b).clone()
                } else {
                    b.subst_dim(k, d)?
                };
                Ex::Sg(out, Box::new(b))
            }
            Ex::Tuple(xs) => Ex::Tuple(
                xs.iter()
                    .map(|e| e.subst_dim(k, d))
                    .collect::<Option<Vec<_>>>()?,
            ),
            Ex::Record(fs) => Ex::Record(
                fs.iter()
                    .map(|(f, e)| Some((f.clone(), e.subst_dim(k, d)?)))
                    .collect::<Option<Vec<_>>>()?,
            ),
            Ex::Ext(ds, a, fs) => {
                if ds.iter().any(|x| x == k) {
                    self.clone()
                } else if ds.iter().any(|x| captures(x)) {
                    return None;
                } else {
                    Ex::Ext(ds.clone(), Box::new(a.subst_dim(k, d)?), faces(fs)?)
                }
            }
            Ex::Partial(c, a) => Ex::Partial(cof_subst(c, &dim), Box::new(a.subst_dim(k, d)?)),
            Ex::Sub(a, fs) => Ex::Sub(Box::new(a.subst_dim(k, d)?), faces(fs)?),
            Ex::Sys(fs) => Ex::Sys(faces(fs)?),
            Ex::Coe(r, s, x, a, e) => {
                let a2 = if x == k {
                    (**a).clone()
                } else if captures(x) {
                    return None;
                } else {
                    a.subst_dim(k, d)?
                };
                Ex::Coe(
                    dim(r),
                    dim(s),
                    x.clone(),
                    Box::new(a2),
                    Box::new(e.subst_dim(k, d)?),
                )
            }
            Ex::Hcom(r, s, cap, ts) => {
                Ex::Hcom(dim(r), dim(s), Box::new(cap.subst_dim(k, d)?), tubes(ts)?)
            }
            Ex::Com(r, s, x, a, cap, ts) => {
                let a2 = if x == k {
                    (**a).clone()
                } else if captures(x) {
                    return None;
                } else {
                    a.subst_dim(k, d)?
                };
                Ex::Com(
                    dim(r),
                    dim(s),
                    x.clone(),
                    Box::new(a2),
                    Box::new(cap.subst_dim(k, d)?),
                    tubes(ts)?,
                )
            }
            Ex::V(r, a, b, e) => Ex::V(
                dim(r),
                Box::new(a.subst_dim(k, d)?),
                Box::new(b.subst_dim(k, d)?),
                Box::new(e.subst_dim(k, d)?),
            ),
            Ex::Vin(r, a, b) => Ex::Vin(
                dim(r),
                Box::new(a.subst_dim(k, d)?),
                Box::new(b.subst_dim(k, d)?),
            ),
            Ex::Vproj(r, a, b) => Ex::Vproj(
                dim(r),
                Box::new(a.subst_dim(k, d)?),
                Box::new(b.subst_dim(k, d)?),
            ),
        })
    }

    pub fn app(head: Ex, args: Vec<EArg>) -> Ex {
        if args.is_empty() {
            return head;
        }
        match head {
            // a hole in head position cannot be inferred; the whole application is the hole
            Ex::Hole(h) => Ex::Hole(h),
            // a projection of a pair or record literal is its component (antt cannot project a
            // bare literal, which has no type of its own; the emitter's Σ's are nested binary,
            // so only .0 / .1 occur on a pair)
            Ex::Tuple(mut xs)
                if xs.len() == 2
