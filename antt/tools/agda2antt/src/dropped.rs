






















                            "its clause may leave parameters out, and Agda did not say where its record argument stands".into(),
                            "its clause may leave parameters out, and its dump, made by an older agda2antt, does not say where its record argument stands: dump its file again".into(),
                            f.clone(),
                            f.clone(),
                            info: dom.info,
                            value: Rc::new(Term::Var(upto - 1 - (m + i), Vec::new())),
                        "a λ in its body is hidden where the binder of its type at that position is explicit, or the other way round, though by Agda's account its clause leaves no parameter out".into(),
                        "Agda puts its record argument at binder {} of its type, and too few binders follow it ({} needed)",
                        ));
                        ));
                        break;
                        break;
                        call.push(Arg {
                        f.clone(),
                        m + 1,
                        report.refused.push((
                        report.refused.push((
                        sh.after
                        });
                    "its clause leaves parameters out, and the function has more than one clause or a pattern that is not a plain variable".into(),
                    "its λ's variable is not the last argument of {}",
                    "{} is given more arguments than its type has binders",
                    ));
                    ),
                    // g's record argument and what follows it: f's binders from m on, in order
                    body: Some(Rc::new(new_body)),
                    break;
                    break;
                    continue;
                    continue;
                    f.clone(),
                    f.clone(),
                    for (i, (dom, _)) in sg[args.len()..].iter().enumerate() {
                    format!(
                    if misplaced || (lams.is_empty() && left_out_call(inner) && p < sf.len()) {
                    if plain && p < sf.len() && shape(lib, &lams, inner).is_ok() {
                    info: dom.info,
                    info: x.info,
                    let mut call: Vec<Arg<Rc<Term>>> = args.clone();
                    let sg = spine(&lib.entries[g].ty);
                    name: if x == "_" { "x".into() } else { x.clone() },
                    pats,
                    q.text
                    q.text
                    report.refused.push((
                    report.refused.push((f.clone(), why));
                    tel,
                    Term::Def(g.clone(), call)
                    ty: dom.value.clone(),
                    value: Pattern::Var(p + r - 1 - j),
                    value: Pattern::Var(r - 1 - i),
                    }
                    }
                    }
                "written out, nothing to do: copies of record fields (or of functions Agda treats like fields) out of an inner module that is itself still to be applied. Agda's clause for such a copy skips the parameters between the applying module's own and the record argument, and the clause now binds them. After each name, how many parameters were bound and how many of them its signature writes explicit: {}",
                "{f}: {:?}",
                "{}: its clause does not match the binders of its type ({why}); it is emitted as a hole",
                ("Celled.get", 1, 0),
                ("Celled.inner", 1, 0),
                ("Inner.get", 1, 1),
                ("Packed.item", 1, 0),
                ("Packed.same", 1, 1),
                ("Sized.get", 1, 0),
                ("Tagged.lab", 1, 0),
                ("Tagged.twin", 1, 1),
                ("Twin.get", 1, 0),
                ("Twin.inner", 1, 0),
                ("TwinL.get", 2, 1),
                ("TwinL.inner", 2, 1),
                ));
                ));
                ));
                ));
                .any(|(j, v)| sf.get(p + j).is_some_and(|b| b.0.info.visibility != *v));
                .collect();
                .collect();
                .count();
                .enumerate()
                .enumerate()
                .filter(|&k| slots.binders[k].slot == Slot::Explicit)
                .find(|(q, _)| &*q.text == f)
                .iter()
                .iter()
                .iter()
                .iter()
                .map(|(_, why)| why.as_str())
                .map(|(f, n, e)| format!("{} ({n} bound, {e} explicit)", f.text))
                .map(|(j, x)| Arg {
                .pats
                .refused
                .written
                // (an irrelevant definition, whose name Agda will not elaborate) any clause that could
                // A clause that shows neither is printed as stored, right or wrong.
                // be a copy's: with binders to spare, it has one of the two shapes
                // In an older dump only two signs show: the misplaced λ, and 'g ū' with ū left out.
                // the clause leaves out the parameters from p up to the record argument
                // under the λ, variable 0 is the record argument and stays; the clause's own
                // variables move past the parameters now bound between
                _ => unreachable!("shape() takes only a call of a definition"),
                after: sq.len() - args.len() - 1,
                after: sq.len() - args.len(),
                break;
                break;
                Clause {
                Err(why) => {
                explicit,
                f.clone(),
                f.text
                lambda: false,
                lambda: true,
                m - p,
                matches!(args.last().map(|a| &*a.value), Some(Term::Var(0, es)) if es.is_empty());
                names.join(", ")
                None => format!("{l}\n"),
                Ok(sh) => sh,
                panic!("{f}: the written-out clause's body is not a call of a definition")
                panic!("{f}: the written-out clause's body is not a call of a definition")
                pats.push(Arg {
                Principal::At(_) | Principal::None => {
                Principal::At(_) | Principal::None if !misplaced => continue,
                Principal::At(m) if m > p => m,
                Principal::NotSaid => {
                Principal::Unknown => {
                report.refused.push((
                report.refused.push((
                return Err(format!(
                return Err(format!(
                return Err(format!("it passes {} an argument of its own", q.text));
                return Err(format!("{} takes no further argument", q.text));
                Some(at) => format!("{})\n", &l[..at]),
                t if sh.lambda => db::shift(t, (m - p) as isize, 1),
                tel.push(Binder {
                Term::Def(g, args) => {
                why(f)
                why(f).is_some_and(|w| w.contains("dump its file again")),
                }
                }
                }
                }
                }
                })
                });
                });
                },
            "Neighbor.Re._.Alone.app",
            "Neighbor.Re._.Inner.fst0",
            "Neighbor.ReV._.Inner.app",
            "the dump has no entry for {} (dump the module that declares it too)",
            )
            ));
            ));
            );
            .any(|(_, why)| !why.ends_with("dump its file again"))
            .collect()
            .collect();
            .find(|q| &*q.text == name)
            .iter()
            .iter()
            .iter()
            .map(|(f, bound, explicit)| (format!("UseInnerOpen.{re}._.{f}"), bound, explicit))
            .map(|(f, n, e)| (f.text.to_string(), *n, *e))
            .map(|l| match l.rfind(" (principal ") {
            .order
            .refused
            .unwrap_or_else(|| panic!("{name} is not in the dump"));
            .written
            // A and x left out, then c, then c'
            // A and Z left out, then c (the last pattern but one), then app's own argument
            // a λ of another visibility than the binder it would bind: the clause leaves parameters out
            // argument (the λ form) or to g's last one (the call form, which passes those on)
            // n, x, c and c': what follows the record is passed on
            // one more telescope entry and pattern for each binder from p up to the record
            3
            [
            ]
            assert!(
            assert!(q.text.starts_with("InnerOpen.Twin._."), "{f}: {}", q.text);
            assert_eq!(&*q.text, "Neighbor.R._.app");
            assert_eq!(*args[2].value, Term::Var(1, Vec::new()), "{f}");
            assert_eq!(*args[2].value, Term::Var(1, Vec::new()), "{f}");
            assert_eq!(*args[3].value, Term::Var(0, Vec::new()), "{f}");
            assert_eq!(*args[3].value, Term::Var(0, Vec::new()), "{f}");
            assert_eq!(args.len(), 4, "{f}");
            assert_eq!(c.pats.len(), 4, "{f}");
            assert_eq!(c.pats.len(), 4, "{f}");
            changed.push((
            clause_of(&lib, "UseInnerOpen.ReF._.Inner.get").pats.len(),
            continue;
            e.defn = Defn::Function(vec![clause]);
            for (dom, x) in &sf[p..upto] {
            for (i, (dom, _)) in sf[p..upto].iter().enumerate() {
            format!(
            if !args.iter().all(|a| matches!(&*a.value, Term::Unknown)) {
            if !ends_in_the_variable {
            if !plain {
            if sq.len() < args.len() {
            if sq.len() <= args.len() {
            if upto > sf.len() {
            let (lams, inner) = lambdas(body);
            let c = clause_of(&lib, f);
            let c = clause_of(&lib, f);
            let ends_in_the_variable =
            let explicit = (p..m)
            let m = match e.principal {
            let misplaced = lams
            let mut pats: Vec<Arg<Pattern>> = c
            let mut tel = c.tel.clone();
            let names: Vec<String> = self
            let new_body = match &**inner {
            let p = c.pats.len();
            let plain = cs.len() == 1 && c.binds_leading_binders();
            let r = upto - p;
            let sh = match shape(lib, &lams, inner) {
            let slots = sig::compute(&e.ty, &lib.entries, force_explicit);
            let Some(body) = &c.body else { continue };
            let Some(Term::Def(q, args)) = c.body.as_deref() else {
            let Some(Term::Def(q, args)) = c.body.as_deref() else {
            let upto = if sh.lambda { m + 1 } else { m + 1 + sh.after };
            Ok(Shape {
            Ok(Shape {
            out.push("for each function emitted as a hole above that does not say to dump its file again: the converter does not handle the shape; a hand-written override can stand in for the declaration (README, The port tree), and the converter's maintainers want to hear of it".into());
            out.push(format!(
            panic!("the written-out clause's body is not a call of a definition")
            panic!("the written-out clause's body is not a call of a definition")
            panic!("the written-out clause's body is not a call of a definition")
            panic!("the written-out clause's body is not a call of a definition")
            panic!("{name} is not a function")
            q.text
            report
            report.written.push((f, n, explicit));
            }
            }
            }
            }
            }
            }
            }
            }
            })
            })
            })
            };
            };
            };
            };
            };
        ));
        );
        // a call with every argument left out, whether or not it leaves parameters out; a field's
        // an ordinary function is untouched
        // and 'inner' as their originals, which nothing else calls at a bound variable. They are
        // as Agda stores it: the applying module's n, then a λ over the record argument
        // c's type names it), Sized's X, or an x whose type is a named type in the copy, a variable
        // Celled.get copies a definition of Cell's own module, whose record argument Agda names r
        // copies that Twin holds, so their own binders, Twin's parameters, show that c' follows c.
        // copy, whose λ is visible where the next binder is hidden
        // each binds one parameter, TwinL's two (x and c'): 'a' (hidden only in Packed.item, where
        // fixtures/copies Neighbor: Inner (y : R …) (c : R …) opens c; the copies under Re (y
        // hidden) and ReV (y visible, so that the stored clause type-checks with y for the
        // in the original. 'got' stays: Agda copies it with its arguments written. ReF: the same.
        // InnerOpen's Twin {x} (c c' : Cell A x) opens c. The copies under Re name Twin's own 'get'
        // n, a, b, and the field at b: the last pattern's variable
        // n, a, c, and the original at its two left-out arguments and c
        // n, x, c', c
        // Neighbor's Alone opens its only parameter: under Re the record follows n at once
        // record) both get n, y, c and app's own argument, and call R's app at c
        // type too: the clause still ends at c, the third
        // under ReF the type has a fourth binder, the function's own argument, of the record's
        // UseInnerOpen's dump alone says where each copy's record argument stands
        // where the copy's is c: InnerOpen's own copy of it shows that c is the record
        [] => {
        [_] => {
        ] {
        _ => Err("its body has more than one λ".into()),
        apply(lib, false)
        assert!(matches!(stored.body.as_deref(), Some(Term::Lam(..))));
        assert!(report.refused.is_empty(), "{:?}", report.refused);
        assert!(report.refused.is_empty(), "{:?}", report.refused);
        assert!(report.refused.is_empty(), "{:?}", report.refused);
        assert!(report.refused.is_empty(), "{:?}", report.refused);
        assert!(report.written.is_empty(), "{:?}", report.written);
        assert_eq!(
        assert_eq!(&*q.text, "Boxes.Box.get");
        assert_eq!(&*q.text, "Boxes.Cell._.get");
        assert_eq!(&*q.text, "InnerOpen.Packed.same");
        assert_eq!(*args.last().unwrap().value, Term::Var(0, Vec::new()));
        assert_eq!(*args.last().unwrap().value, Term::Var(0, Vec::new()));
        assert_eq!(*args[2].value, Term::Var(0, Vec::new()));
        assert_eq!(*args[2].value, Term::Var(0, Vec::new()));
        assert_eq!(args.len(), 3);
        assert_eq!(args.len(), 3);
        assert_eq!(c.pats.len(), 3);
        assert_eq!(c.pats.len(), 3);
        assert_eq!(c.pats.len(), 3);
        assert_eq!(c.pats.len(), 3);
        assert_eq!(clause_of(&lib, "Neighbor.Re._.Alone.app").pats.len(), 1);
        assert_eq!(clause_of(&lib, "UseInnerOpen.Re._.TwinL.get").pats.len(), 4);
        assert_eq!(report.written.len(), 24);
        assert_eq!(stored.pats.len(), 1);
        assert_eq!(why("Neighbor.v"), None);
        assert_eq!(written, [copies_under("Re"), copies_under("ReF")].concat());
        binders.push((dom.clone(), x.clone()));
        cs[0].clone()
        dump.lines()
        for c in cs {
        for f in [
        for f in ["Neighbor.Re._.Inner.app", "Neighbor.ReV._.Inner.app"] {
        for f in ["UseInnerOpen.Re._.Twin.get", "UseInnerOpen.Re._.Twin.inner"] {
        if !args.is_empty() && args.iter().all(|a| matches!(&*a.value, Term::Unknown)))
        if !self.written.is_empty() {
        if let Some(e) = lib.entries.get_mut(&f) {
        if self
        let c = clause_of(&lib, "UseInnerOpen.Re._.Celled.get");
        let c = clause_of(&lib, "UseInnerOpen.Re._.Inner.get");
        let c = clause_of(&lib, "UseInnerOpen.Re._.Packed.same");
        let c = clause_of(&lib, "UseInnerOpen.ReF._.Packed.same");
        let copies_under = |re: &str| {
        let Defn::Function(cs) = &e.defn else {
        let Defn::Function(cs) = &lib.entries[q].defn else {
        let e = &lib.entries[f];
        let mut lib = both();
        let mut lib = Library::parse(&older(NEIGHBOR)).unwrap();
        let mut lib = Library::parse(NEIGHBOR).unwrap();
        let mut lib = Library::parse(NEIGHBOR).unwrap();
        let mut lib = Library::parse(USE_INNER_OPEN).unwrap();
        let mut lib = Library::parse(USE_INNER_OPEN).unwrap();
        let mut out = Vec::new();
        let mut written: Vec<(String, usize, usize)> = report
        let q = lib
        let report = run(&mut lib);
        let report = run(&mut lib);
        let report = run(&mut lib);
        let report = run(&mut lib);
        let report = run(&mut lib);
        let sf = spine(&e.ty);
        let Some(Term::Def(_, args)) = c.body.as_deref() else {
        let Some(Term::Def(q, args)) = c.body.as_deref() else {
        let Some(Term::Def(q, args)) = c.body.as_deref() else {
        let Some(Term::Def(q, args)) = c.body.as_deref() else {
        let stored = clause_of(&lib, "UseInnerOpen.Re._.Inner.get");
        let why = |f: &str| {
        lib
        lib.merge(Library::parse(INNER_OPEN).unwrap());
        out
        out.extend(self.refused.iter().map(|(f, why)| {
        return Err("its body is not a call of a definition".into());
        return Err(format!(
        t = cod;
        t = inner;
        vs.push(*v);
        written.sort();
        {
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }));
        };
        };
        };
        };
        };
        };
        };
        };
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    (vs, t)
    /// applied; InnerOpen's own dump holds the inner modules' own copies.
    /// each function the pass refused, and why: the emitter prints a hole with this reason
    /// each function written out: how many parameters its clause now also binds, and how many of
    /// fixtures/copies: UseInnerOpen re-exports InnerOpen with its inner modules still to be
    /// The dump as an agda2antt older than '(principal K)' made it.
    /// the fewest binders the function's type may have after the record argument
    /// those its signature writes explicit
    /// whether the body is 'λ r → q ū r' (else it is 'g ū')
    after: usize,
    binders
    const INNER_OPEN: &str = include_str!("../fixtures/copies/dumps/InnerOpen.dump");
    const NEIGHBOR: &str = include_str!("../fixtures/copies/dumps/Neighbor.dump");
    const USE_INNER_OPEN: &str = include_str!("../fixtures/copies/dumps/UseInnerOpen.dump");
    fn a_copied_field_s_clause_binds_the_parameters_before_its_record_argument() {
    fn a_copy_whose_record_argument_comes_next_stays_as_stored() {
    fn a_parameter_of_the_record_s_type_before_the_record_is_not_taken_for_it() {
    fn an_older_dump_s_clause_that_may_leave_parameters_out_is_refused() {
    fn both() -> Library {
    fn clause_of(lib: &Library, name: &str) -> Clause {
    fn older(dump: &str) -> String {
    fn run(lib: &mut Library) -> Report {
    fn the_dump_of_the_file_that_declares_the_inner_modules_is_not_needed() {
    for (f, clause, n, explicit) in changed {
    for f in &lib.order {
    lambda: bool,
    let mut binders = Vec::new();
    let mut changed: Vec<(QName, Clause, usize, usize)> = Vec::new();
    let mut report = Report::default();
    let mut t = body;
    let mut t = ty;
    let mut vs = Vec::new();
    let Some(qe) = lib.entries.get(q) else {
    let sq = spine(&qe.ty);
    let Term::Def(q, args) = inner else {
    match lams {
    matches!(body, Term::Def(_, args)
    pub fn lines(&self) -> Vec<String> {
    pub refused: Vec<(QName, String)>,
    pub written: Vec<(QName, usize, usize)>,
    report
    use super::*;
    while let Term::Lam(v, _, inner) = &**t {
    while let Term::Pi(dom, x, cod) = t {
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
#[cfg(test)]
#[derive(Debug, Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! (Entry::principal). The pass binds d̄, 'f p̄ d̄ r = R.f r', or refuses the clause, which the
//! A field (or a function Agda treats like one) copied out of a module that is itself still to be
//! applied is stored as 'f p̄ = λ r → R.f r' or 'f p̄ = g ū', while its TYPE has the inner module's
//! emitter then prints as a hole (README, Translation rules).
//! parameters d̄ between p̄ and the record argument r. The dump says where r stands, as Agda has it
//! Writes out the parameters that Agda leaves out of the clause of a copied projection.
/// 'force_explicit' must be what the printer is given: the converter's --explicit-implicits.
/// Agda), against the called definition's own type.
/// Reads 'λ r → q ū r' (q's last argument the λ's variable) or 'g ū' (every one of ū left out by
/// The body's leading λs, outermost first, and what is under them.
/// What a clause's body says of the record argument that is still to come.
/// What the pass did, for emit-summary.txt and the emitter.
/// Whether 'body' is 'g ū' with ū not empty and all of it left out by Agda.
fn lambdas(body: &Rc<Term>) -> (Vec<Visibility>, &Rc<Term>) {
fn left_out_call(body: &Term) -> bool {
fn shape(lib: &Library, lams: &[Visibility], inner: &Term) -> Result<Shape, String> {
fn spine(ty: &Term) -> Spine {
impl Report {
mod tests {
pub fn apply(lib: &mut Library, force_explicit: bool) -> Report {
pub struct Report {
struct Shape {
type Spine = Vec<(Arg<Rc<Term>>, String)>;
use crate::emit::Library;
use crate::emit::sig::{self, Slot};
use crate::syntax::{Arg, Binder, Clause, Defn, Pattern, Principal, QName, Term, Visibility, db};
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
