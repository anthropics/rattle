// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Writes out the parameters that Agda leaves out of the clause of a copied projection.
//!
//! A field (or a function Agda treats like one) copied out of a module that is itself still to be
//! applied is stored as 'f p̄ = λ r → R.f r' or 'f p̄ = g ū', while its TYPE has the inner module's
//! parameters d̄ between p̄ and the record argument r. The dump says where r stands, as Agda has it
//! (Entry::principal). The pass binds d̄, 'f p̄ d̄ r = R.f r', or refuses the clause, which the
//! emitter then prints as a hole (README, Translation rules).

use std::rc::Rc;

use crate::emit::Library;
use crate::emit::sig::{self, Slot};
use crate::syntax::{Arg, Binder, Clause, Defn, Pattern, Principal, QName, Term, Visibility, db};

/// What the pass did, for emit-summary.txt and the emitter.
#[derive(Debug, Default)]
pub struct Report {
    /// each function written out: how many parameters its clause now also binds, and how many of
    /// those its signature writes explicit
    pub written: Vec<(QName, usize, usize)>,
    /// each function the pass refused, and why: the emitter prints a hole with this reason
    pub refused: Vec<(QName, String)>,
}

impl Report {
    pub fn lines(&self) -> Vec<String> {
        let mut out = Vec::new();
        if !self.written.is_empty() {
            let names: Vec<String> = self
                .written
                .iter()
                .map(|(f, n, e)| format!("{} ({n} bound, {e} explicit)", f.text))
                .collect();
            out.push(format!(
                "written out, nothing to do: copies of record fields (or of functions Agda treats like fields) out of an inner module that is itself still to be applied. Agda's clause for such a copy skips the parameters between the applying module's own and the record argument, and the clause now binds them. After each name, how many parameters were bound and how many of them its signature writes explicit: {}",
                names.join(", ")
            ));
        }
        out.extend(self.refused.iter().map(|(f, why)| {
            format!(
                "{}: its clause does not match the binders of its type ({why}); it is emitted as a hole",
                f.text
            )
        }));
        if self
            .refused
            .iter()
            .any(|(_, why)| !why.ends_with("dump its file again"))
        {
            out.push("for each function emitted as a hole above that does not say to dump its file again: the converter does not handle the shape; a hand-written override can stand in for the declaration (README, The port tree), and the converter's maintainers want to hear of it".into());
        }
        out
    }
}

type Spine = Vec<(Arg<Rc<Term>>, String)>;

fn spine(ty: &Term) -> Spine {
    let mut binders = Vec::new();
    let mut t = ty;
    while let Term::Pi(dom, x, cod) = t {
        binders.push((dom.clone(), x.clone()));
        t = cod;
    }
    binders
}

/// The body's leading λs, outermost first, and what is under them.
fn lambdas(body: &Rc<Term>) -> (Vec<Visibility>, &Rc<Term>) {
    let mut vs = Vec::new();
    let mut t = body;
    while let Term::Lam(v, _, inner) = &**t {
        vs.push(*v);
        t = inner;
    }
    (vs, t)
}

/// What a clause's body says of the record argument that is still to come.
struct Shape {
    /// whether the body is 'λ r → q ū r' (else it is 'g ū')
    lambda: bool,
    /// the fewest binders the function's type may have after the record argument
    after: usize,
}

/// Reads 'λ r → q ū r' (q's last argument the λ's variable) or 'g ū' (every one of ū left out by
/// Agda), against the called definition's own type.
fn shape(lib: &Library, lams: &[Visibility], inner: &Term) -> Result<Shape, String> {
    let Term::Def(q, args) = inner else {
        return Err("its body is not a call of a definition".into());
    };
    let Some(qe) = lib.entries.get(q) else {
        return Err(format!(
            "the dump has no entry for {} (dump the module that declares it too)",
            q.text
        ));
    };
    let sq = spine(&qe.ty);
    match lams {
        [_] => {
            let ends_in_the_variable =
                matches!(args.last().map(|a| &*a.value), Some(Term::Var(0, es)) if es.is_empty());
            if sq.len() < args.len() {
                return Err(format!(
                    "{} is given more arguments than its type has binders",
                    q.text
                ));
            }
            if !ends_in_the_variable {
                return Err(format!(
                    "its λ's variable is not the last argument of {}",
                    q.text
                ));
            }
            Ok(Shape {
                lambda: true,
                after: sq.len() - args.len(),
            })
        }
        [] => {
            if sq.len() <= args.len() {
                return Err(format!("{} takes no further argument", q.text));
            }
            if !args.iter().all(|a| matches!(&*a.value, Term::Unknown)) {
                return Err(format!("it passes {} an argument of its own", q.text));
            }
            Ok(Shape {
                lambda: false,
                after: sq.len() - args.len() - 1,
            })
        }
        _ => Err("its body has more than one λ".into()),
    }
}

/// Whether 'body' is 'g ū' with ū not empty and all of it left out by Agda.
fn left_out_call(body: &Term) -> bool {
    matches!(body, Term::Def(_, args)
        if !args.is_empty() && args.iter().all(|a| matches!(&*a.value, Term::Unknown)))
}

/// 'force_explicit' must be what the printer is given: the converter's --explicit-implicits.
pub fn apply(lib: &mut Library, force_explicit: bool) -> Report {
    let mut report = Report::default();
    let mut changed: Vec<(QName, Clause, usize, usize)> = Vec::new();
    for f in &lib.order {
        let e = &lib.entries[f];
        let Defn::Function(cs) = &e.defn else {
            continue;
        };
        let sf = spine(&e.ty);
        for c in cs {
            let Some(body) = &c.body else { continue };
            let p = c.pats.len();
            let (lams, inner) = lambdas(body);
            let plain = cs.len() == 1 && c.binds_leading_binders();
            // a λ of another visibility than the binder it would bind: the clause leaves parameters out
            let misplaced = lams
                .iter()
                .enumerate()
                .any(|(j, v)| sf.get(p + j).is_some_and(|b| b.0.info.visibility != *v));
            let m = match e.principal {
                // the clause leaves out the parameters from p up to the record argument
                Principal::At(m) if m > p => m,
                Principal::At(_) | Principal::None if !misplaced => continue,
                Principal::At(_) | Principal::None => {
                    report.refused.push((
                        f.clone(),
                        "a λ in its body is hidden where the binder of its type at that position is explicit, or the other way round, though by Agda's account its clause leaves no parameter out".into(),
                    ));
                    break;
                }
                // (an irrelevant definition, whose name Agda will not elaborate) any clause that could
                // be a copy's: with binders to spare, it has one of the two shapes
                Principal::Unknown => {
                    if plain && p < sf.len() && shape(lib, &lams, inner).is_ok() {
                        report.refused.push((
                            f.clone(),
                            "its clause may leave parameters out, and Agda did not say where its record argument stands".into(),
                        ));
                        break;
                    }
                    continue;
                }
                // In an older dump only two signs show: the misplaced λ, and 'g ū' with ū left out.
                // A clause that shows neither is printed as stored, right or wrong.
                Principal::NotSaid => {
                    if misplaced || (lams.is_empty() && left_out_call(inner) && p < sf.len()) {
                        report.refused.push((
                            f.clone(),
                            "its clause may leave parameters out, and its dump, made by an older agda2antt, does not say where its record argument stands: dump its file again".into(),
                        ));
                        break;
                    }
                    continue;
                }
            };
            if !plain {
                report.refused.push((
                    f.clone(),
                    "its clause leaves parameters out, and the function has more than one clause or a pattern that is not a plain variable".into(),
                ));
                break;
            }
            let sh = match shape(lib, &lams, inner) {
                Ok(sh) => sh,
                Err(why) => {
                    report.refused.push((f.clone(), why));
                    break;
                }
            };
            // one more telescope entry and pattern for each binder from p up to the record
            // argument (the λ form) or to g's last one (the call form, which passes those on)
            let upto = if sh.lambda { m + 1 } else { m + 1 + sh.after };
            if upto > sf.len() {
                report.refused.push((
                    f.clone(),
                    format!(
                        "Agda puts its record argument at binder {} of its type, and too few binders follow it ({} needed)",
                        m + 1,
                        sh.after
                    ),
                ));
                break;
            }
            let r = upto - p;
            let mut tel = c.tel.clone();
            for (dom, x) in &sf[p..upto] {
                tel.push(Binder {
                    name: if x == "_" { "x".into() } else { x.clone() },
                    ty: dom.value.clone(),
                });
            }
            let mut pats: Vec<Arg<Pattern>> = c
                .pats
                .iter()
                .enumerate()
                .map(|(j, x)| Arg {
                    info: x.info,
                    value: Pattern::Var(p + r - 1 - j),
                })
                .collect();
            for (i, (dom, _)) in sf[p..upto].iter().enumerate() {
                pats.push(Arg {
                    info: dom.info,
                    value: Pattern::Var(r - 1 - i),
