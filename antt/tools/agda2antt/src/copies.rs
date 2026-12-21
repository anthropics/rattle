// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a module application copies.
//!
//! 'open import M a', 'module X = M a' and 'let open M a in …' make Agda create, in the applying
//! module, a copy of every data type, record, constructor and field that M declares. Reflection
//! shows a copied data type as a data type whose constructors' types end in the ORIGINAL type
//! (emitted as a declaration, antt refuses it: NotASignature); a copied record as a record
//! whose constructor builds the original (a second nominal record to antt, which does not match
//! the first); a copied constructor under two names, one listed by its copied type and one that
//! terms use; and a copied field as a one-clause function that is the original field.
//!
//! This pass rewrites the decoded dump so that every use of a copy is a use of the original at the
//! arguments the copy stands for, and drops the copies. What the copy stands for is read from
//! Agda's own type of the copy's constructors, never from names alone, and is then CHECKED: the
//! type Agda gives each copied type, constructor and field must be the original's at those
//! arguments. A copy the pass recognizes and cannot resolve is left as Agda shows it (emitted as
//! the declaration Agda reflects, which antt will not take for the original) and reported with the
//! reason. After the rewrite nothing that is kept may mention anything that was dropped: a
//! violation is an error of the tool, not a refusal. Two copies cannot be recognized at all,
//! since nothing of theirs builds the original: that of a data type with no constructors, and
//! that of a higher inductive type with none but path constructors.
//!
//! What Agda 2.8.0 shows of a copy, as relied on here. The unit tests below pin each rewrite on
//! hand-written records; the fixture development under fixtures/copies pins all six on Agda's
//! own dumps.
//!  1. the type of a copied type's constructor ends in the original type applied to its
//!     parameters, which are terms over the copy's own parameters (a copy of a copy shows the
//!     ultimate original);
//!  2. a copied type lists its constructors (a record: its fields) in the original's order and
//!     under the original's last name parts; a data type copied for SOME of its constructors
//!     lists the others as the original's own names (read_data), and a record copied for its
//!     constructor lists its fields under the original's own names (read_record);
//!  3. a copied record lists its own copied constructor, and its own copied field names unless
//!     it was copied for its constructor (item 2);
//!  4. a constructor TERM carries its type's parameters first (hidden, printed 'unknown'), then
//!     its fields, possibly fewer than it has;
//!  5. a constructor of a copy may also go by a second name, whose 'data-cons' entry names the
//!     copy and which the copy's own list does not hold; terms then use it;
//!  6. where the applied module opens a record ('open R public'), a copied field also goes by a
//!     second name, a function that is the field; projection patterns use it.
//!
//! In every dump seen a constructor PATTERN names the original's constructor and an applied
//! projection the original's field, so that the rewriting of a constructor pattern and of a
//! copied field applied as a function is reached by no dump seen; both are kept for a dump that
//! spells them by the copy, and a pattern that then carries anything but fields refuses the copy.

use crate::emit::{Library, clauses_refs, pi_arity, term_refs};
use crate::syntax::{
    Arg, ArgInfo, Binder, Clause, Defn, Entry, Literal, Pattern, QName, Sort, Term, Visibility, db,
};
use std::cell::RefCell;
use std::collections::{HashMap, HashSet};
use std::fmt;
use std::rc::Rc;

type Args = Vec<Arg<Rc<Term>>>;

/// A copied type former or field: 'copy x̄ ē' means 'orig ā ē', the ā terms over the copy's
/// parameters x̄ (de Bruijn: the last parameter is 0).
#[derive(Clone, Debug)]
struct Head {
    orig: QName,
    /// the copy's parameters
    pars: usize,
    /// the original's parameters, as terms over the copy's
    args: Args,
    /// how each of the copy's parameters is bound, for a use that leaves some out
    binders: Vec<(ArgInfo, String)>,
}

/// A copied constructor (under either of its names).
#[derive(Clone, Debug)]
struct Con {
    orig: QName,
    /// the parameters of the copy's type, which a constructor term carries first
    copy_pars: usize,
    /// the parameters of the original's type
    orig_pars: usize,
    fields: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Kind {
    Data,
    Record,
}

/// A data type or record recognized as a copy, before it is checked.
#[derive(Clone, Debug)]
struct Candidate {
    copy: QName,
    kind: Kind,
    head: Head,
    cons: Vec<ConPair>,
    /// a record's fields: (the copy's, the original's)
    fields: Vec<(QName, QName)>,
}

/// A constructor the copy lists, the original's at its position, and their number of fields.
#[derive(Clone, Debug)]
struct ConPair {
    copy: QName,
    orig: QName,
    fields: usize,
}

/// Why a copy is left as Agda shows it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Why {
    /// a name it lists, or the type its constructors build, has no entry in the dump
    NoEntry(QName),
    /// its constructors' types do not all end in one type at the same parameters
    ConstructorsDisagree,
    /// a copy of a higher inductive type: a path constructor's type ends in a path, and its
    /// terms carry dimensions after its fields, which the rewriting does not count
    PathConstructors,
    /// what its constructors build is not a type of its own kind
    NotOfItsKind(QName),
    /// what its constructors build is itself a copy, resolved or not (Agda 2.8.0 shows a copy of a
    /// copy as a copy of the original, so this is not chased)
    CopyOfACopy(QName),
    /// it has another number of constructors (a record: fields) than the original
    Count {
        what: &'static str,
        copy: usize,
        orig: usize,
    },
    /// at one position the two names' last parts differ
    Names { copy: QName, orig: QName },
    /// it lists a name the original lists too, elsewhere than where the original lists it
    ListsTheOriginals(QName),
    /// every constructor it lists (a record: its one constructor) is the original's own
    OnlyTheOriginals,
    /// a copy that is left as Agda shows it names this copy or something of it
    NamedByALeftCopy { name: QName, by: QName },
    /// the original's parameters cannot be read off its constructor's type
    Parameters(&'static str),
    /// Agda's type of this name is not the original's at the parameters read off
    TypeDisagrees(QName),
    /// a copied field is not defined as the original field at this position
    FieldDefinition(QName),
    /// a second constructor name that none of its listed constructors bears
    SecondName(QName),
    /// a use that the pass cannot rewrite
    Use { within: QName, what: &'static str },
}

impl fmt::Display for Why {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Why::NoEntry(q) => write!(f, "the dump has no entry for {q}, which it lists or builds"),
            Why::ConstructorsDisagree => f.write_str(
                "its constructors' types do not all end in one type at the same parameters",
            ),
            Why::PathConstructors => f.write_str(
                "it has path constructors, and a copy of a higher inductive type is not resolved",
            ),
            Why::NotOfItsKind(q) => write!(
                f,
                "its constructors build {q}, which is not a type of the same kind (data or record)"
            ),
            Why::CopyOfACopy(q) => write!(
                f,
                "its constructors build {q}, itself a module-application copy, resolved or not (a copy of a copy is not followed further)"
            ),
            Why::Count { what, copy, orig } => {
                write!(f, "it lists {copy} {what} where the original lists {orig}")
            }
            Why::Names { copy, orig } => write!(
                f,
                "at one position it lists {copy} where the original lists {orig}"
            ),
            Why::ListsTheOriginals(q) => write!(f, "it lists {q}, which the original lists too"),
            Why::NamedByALeftCopy { name, by } => write!(
                f,
                "{by}, a copy that is left as Agda shows it, names {name}, which resolving this one would drop"
            ),
            Why::OnlyTheOriginals => f.write_str(
                "every constructor it lists is the original's own, so nothing shows what the module was applied to",
            ),
            Why::Parameters(what) => write!(
                f,
                "the original's parameters cannot be read off its constructor's type: {what}"
            ),
            Why::TypeDisagrees(q) => write!(
                f,
                "Agda's type of {q} is not the original's type at the arguments the module was applied to"
            ),
            Why::FieldDefinition(q) => write!(
                f,
                "the definition of {q} does not name the original's field at its position"
            ),
            Why::SecondName(q) => write!(
                f,
                "{q} names a constructor of it, but no constructor it lists has that last name"
            ),
            Why::Use { within, what } => write!(f, "a use of it in {within} {what}"),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Refusal {
    pub copy: QName,
    pub why: Why,
}

impl fmt::Display for Refusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "the module-application copy {} is left as Agda shows it, so antt will not take it for the original (tools/agda2antt/README.md, \"Module applications\"): {}",
            self.copy, self.why
        )
    }
}

/// What the pass did, for the log and emit-summary.txt.
#[derive(Debug, Default)]
pub struct Report {
    pub data: usize,
    pub records: usize,
    /// constructor names resolved, second names included
    pub constructors: usize,
    pub fields: usize,
    pub refusals: Vec<Refusal>,
    /// the constructor-less data types of one last name, where there are several: each may be a
    /// copy of another of them or of a type that is not in the dump, and nothing in the dump
    /// says which
    pub indistinguishable: Vec<Vec<QName>>,
}

impl Report {
    pub fn lines(&self) -> Vec<String> {
        let mut out = Vec::new();
        if self.data + self.records + self.constructors + self.fields > 0 {
            out.push(format!(
                "module-application copies resolved to their originals: {} data types, {} records, {} constructor names, {} fields",
                self.data, self.records, self.constructors, self.fields
            ));
        }
        out.extend(self.refusals.iter().map(Refusal::to_string));
        out.extend(self.indistinguishable.iter().map(|group| {
            let names: Vec<&str> = group.iter().map(|q| &*q.text).collect();
            format!(
                "{} are data types without constructors and of the same last name: if any is a module-application copy nothing in the dump shows it, and each is emitted as a type of its own",
                names.join(", ")
            )
        }));
        out
    }
}

fn last_part(q: &QName) -> &str {
    q.text.rsplit('.').next().unwrap_or(&q.text)
}

fn hidden_unknowns(n: usize) -> Args {
    (0..n)
        .map(|_| Arg {
            info: ArgInfo {
                visibility: Visibility::Hidden,
                relevant: true,
                omega: true,
            },
            value: Rc::new(Term::Unknown),
        })
        .collect()
}

/// The type a Π-type ends in, and the number of binders before it.
fn result(t: &Term) -> (usize, &Term) {
    let mut n = 0;
    let mut cur = t;
    while let Term::Pi(_, _, b) = cur {
        n += 1;
        cur = b;
    }
    (n, cur)
}

/// How the first 'n' Π binders of 't' are bound (fewer if it has fewer).
fn binders(t: &Term, n: usize) -> Vec<(ArgInfo, String)> {
    let mut out = Vec::new();
    let mut cur = t;
    while out.len() < n
        && let Term::Pi(a, x, b) = cur
    {
        out.push((a.info, x.clone()));
        cur = b;
    }
    out
}

/// 't' past its first 'n' Π binders (None if it has fewer).
fn past(t: &Term, n: usize) -> Option<&Term> {
    let mut cur = t;
    for _ in 0..n {
        let Term::Pi(_, _, b) = cur else { return None };
        cur = b;
    }
    Some(cur)
}

/// Does 't' mention a variable among the innermost 'n'?
fn mentions_below(t: &Term, n: usize) -> bool {
    (0..n).any(|k| t.mentions(k))
}

/// 'body', a term under the binders that 'args' instantiate (the last argument instantiates
/// variable 0), with all of them instantiated; β-redexes this creates are reduced.
fn instantiate(body: &Term, args: &[Arg<Rc<Term>>]) -> Term {
    let sigma: Vec<Rc<Term>> = args.iter().rev().map(|a| a.value.clone()).collect();
    db::subst(body, 0, &sigma)
}

/// For each record field of 'lib': its record's constructor, the field's position and the
/// record's number of parameters.
/// A field that two records list (a record copied for its constructor lists the ORIGINAL's
/// fields) belongs to the record it is declared in, the one whose name its own name begins with:
/// the constructor and the parameter count are that record's. (Read in the dump's order, so
/// that one input gives one answer: the entries' own map has no order.)
fn projections(lib: &Library) -> HashMap<QName, (QName, usize, usize)> {
    let mut out: HashMap<QName, (QName, usize, usize)> = HashMap::new();
    for q in &lib.order {
        let e = &lib.entries[q];
        if let Defn::Record { con, fields } = &e.defn {
            for (k, f) in fields.iter().enumerate() {
                let declared_here = f.value.text.starts_with(&format!("{}.", q.text));
                if declared_here || !out.contains_key(&f.value) {
                    out.insert(f.value.clone(), (con.clone(), k, pi_arity(&e.ty)));
                }
            }
        }
    }
    out
}

/// 't' with every projection from a record-constructor value computed ('fst (mk a b)' is 'a'),
/// as Agda's own substitution leaves a type; 'instantiate' alone only β-reduces.
fn projected(fields: &HashMap<QName, (QName, usize, usize)>, t: &Term) -> Term {
    let go = |t: &Term| projected(fields, t);
    let args = |sp: &[Arg<Rc<Term>>]| -> Args {
        sp.iter()
            .map(|a| Arg {
                info: a.info,
                value: Rc::new(go(&a.value)),
            })
            .collect()
    };
    match t {
        Term::Def(f, sp) => {
            let sp = args(sp);
            if let Some((con, k, pars)) = fields.get(f)
                && let Some(Term::Con(c, given)) = sp.get(*pars).map(|a| &*a.value)
                && c == con
                && let Some(component) = given.get(pars + k)
            {
                return go(&db::apply(&component.value, &sp[pars + 1..]));
            }
            Term::Def(f.clone(), sp)
        }
        Term::Var(i, sp) => Term::Var(*i, args(sp)),
        Term::Con(c, sp) => Term::Con(c.clone(), args(sp)),
        Term::Meta(m, sp) => Term::Meta(m.clone(), args(sp)),
        Term::Lam(v, x, b) => Term::Lam(*v, x.clone(), Rc::new(go(b))),
        Term::Pi(a, x, b) => Term::Pi(
            Arg {
                info: a.info,
                value: Rc::new(go(&a.value)),
            },
            x.clone(),
            Rc::new(go(b)),
        ),
        Term::PatLam(..) | Term::Sort(_) | Term::Lit(_) | Term::Unknown => t.clone(),
    }
}

/// Equality of two types up to what cannot tell a right pairing from a wrong one: binder names,
/// the decorations of arguments and λs, sorts (any two are taken for equal: antt checks the
/// levels), and anything Agda printed 'unknown'.
fn same_type(a: &Term, b: &Term) -> bool {
    fn args(a: &[Arg<Rc<Term>>], b: &[Arg<Rc<Term>>]) -> bool {
        a.len() == b.len() && a.iter().zip(b).all(|(x, y)| same_type(&x.value, &y.value))
    }
    match (a, b) {
        (Term::Unknown, _) | (_, Term::Unknown) => true,
        (Term::Sort(_), Term::Sort(_)) => true,
        (Term::Var(x, xs), Term::Var(y, ys)) => x == y && args(xs, ys),
        (Term::Con(x, xs), Term::Con(y, ys)) | (Term::Def(x, xs), Term::Def(y, ys)) => {
            x == y && args(xs, ys)
        }
        (Term::Lam(_, _, x), Term::Lam(_, _, y)) => same_type(x, y),
        (Term::Pi(x, _, xb), Term::Pi(y, _, yb)) => {
            same_type(&x.value, &y.value) && same_type(xb, yb)
        }
        _ => a == b,
    }
}

/// The rewriting of uses. Uses it cannot rewrite are left as they are and recorded.
struct Maps {
    /// copied data types, records and fields (a field is applied like a function)
    heads: HashMap<QName, Head>,
    cons: HashMap<QName, Con>,
    /// for each copied constructor and field name, the copied type it belongs to
    owner: HashMap<QName, QName>,
    /// the second names of copied constructors, each with the listed constructor it names
    seconds: Vec<(QName, QName)>,
    /// other names a projection pattern may use for a field: a function that is the field
    /// ('open R public' in an applied module makes one beside the copied field), to the field
    field_aliases: HashMap<QName, QName>,
    problems: RefCell<Vec<Refusal>>,
}

impl Maps {
    fn problem(&self, name: &QName, within: &QName, what: &'static str) {
        let copy = self.owner.get(name).unwrap_or(name).clone();
        self.problems.borrow_mut().push(Refusal {
            copy,
            why: Why::Use {
                within: within.clone(),
                what,
            },
        });
    }

    /// A use of a copy at fewer arguments than it has parameters (a type former passed as a
    /// function): λ-abstracted over the parameters it leaves out, then the original at all of
    /// them.
    fn eta_expanded(&self, h: &Head, given: &[Arg<Rc<Term>>]) -> Term {
        let missing = &h.binders[given.len()..];
        let mut ps: Args = given
            .iter()
            .map(|a| Arg {
                info: a.info,
                value: Rc::new(db::shift(&a.value, missing.len() as isize, 0)),
            })
            .collect();
        ps.extend(missing.iter().enumerate().map(|(j, (info, _))| Arg {
            info: *info,
            value: Rc::new(Term::Var(missing.len() - 1 - j, Vec::new())),
        }));
        let body = Term::Def(
            h.orig.clone(),
            h.args
                .iter()
                .map(|a| Arg {
                    info: a.info,
                    value: Rc::new(instantiate(&a.value, &ps)),
                })
                .collect(),
        );
        missing.iter().rev().fold(body, |body, (info, name)| {
            Term::Lam(info.visibility, name.clone(), Rc::new(body))
        })
    }

    fn args(&self, within: &QName, args: &[Arg<Rc<Term>>]) -> Args {
        args.iter()
            .map(|a| Arg {
                info: a.info,
                value: Rc::new(self.term(within, &a.value)),
            })
            .collect()
    }

    fn term(&self, within: &QName, t: &Term) -> Term {
        match t {
            Term::Var(i, sp) => Term::Var(*i, self.args(within, sp)),
            Term::Def(q, sp) => {
                let sp = self.args(within, sp);
                let Some(h) = self.heads.get(q) else {
                    return Term::Def(q.clone(), sp);
                };
                if sp.len() < h.pars {
                    if h.binders.len() < h.pars {
                        self.problem(
                            q,
                            within,
                            "is applied to fewer arguments than it has parameters, and its type binds fewer still",
                        );
                        return Term::Def(q.clone(), sp);
                    }
                    return self.eta_expanded(h, &sp);
                }
                let (ps, rest) = sp.split_at(h.pars);
                let mut new: Args = h
                    .args
                    .iter()
                    .map(|a| Arg {
                        info: a.info,
                        value: Rc::new(instantiate(&a.value, ps)),
                    })
                    .collect();
                new.extend(rest.iter().cloned());
                Term::Def(h.orig.clone(), new)
            }
            Term::Con(q, sp) => {
                let sp = self.args(within, sp);
                let Some(c) = self.cons.get(q) else {
                    return Term::Con(q.clone(), sp);
                };
                if sp.len() < c.copy_pars || sp.len() > c.copy_pars + c.fields {
                    self.problem(
                        q,
                        within,
                        "is a constructor term with another number of arguments than parameters and fields allow",
                    );
                    return Term::Con(q.clone(), sp);
                }
                let mut new = hidden_unknowns(c.orig_pars);
                new.extend(sp[c.copy_pars..].iter().cloned());
                Term::Con(c.orig.clone(), new)
            }
            Term::Lam(v, n, b) => Term::Lam(*v, n.clone(), Rc::new(self.term(within, b))),
            Term::PatLam(cs, sp) => Term::PatLam(
                cs.iter().map(|c| self.clause(within, c)).collect(),
                self.args(within, sp),
            ),
            Term::Pi(a, n, b) => Term::Pi(
                Arg {
                    info: a.info,
                    value: Rc::new(self.term(within, &a.value)),
                },
                n.clone(),
                Rc::new(self.term(within, b)),
            ),
            Term::Sort(Sort::Set(l)) => Term::Sort(Sort::Set(Rc::new(self.term(within, l)))),
            Term::Sort(Sort::Prop(l)) => Term::Sort(Sort::Prop(Rc::new(self.term(within, l)))),
            Term::Meta(m, sp) => Term::Meta(m.clone(), self.args(within, sp)),
            Term::Lit(Literal::Name(q)) => {
                if self.heads.contains_key(q) || self.cons.contains_key(q) {
                    self.problem(q, within, "is a quoted name");
                }
                t.clone()
            }
            Term::Sort(_) | Term::Lit(_) | Term::Unknown => t.clone(),
        }
    }

    fn pattern(&self, within: &QName, p: &Pattern) -> Pattern {
        match p {
            Pattern::Con(q, ps) => {
                let ps: Vec<Arg<Pattern>> = ps
                    .iter()
                    .map(|a| Arg {
                        info: a.info,
                        value: self.pattern(within, &a.value),
                    })
                    .collect();
                let Some(c) = self.cons.get(q) else {
                    return Pattern::Con(q.clone(), ps);
                };
                if ps.len() != c.fields {
                    self.problem(
                        q,
                        within,
                        "is a constructor pattern with another number of arguments than fields",
                    );
                    return Pattern::Con(q.clone(), ps);
                }
                Pattern::Con(c.orig.clone(), ps)
            }
            Pattern::Dot(t) => Pattern::Dot(Rc::new(self.term(within, t))),
            Pattern::Proj(f) => match (self.heads.get(f), self.field_aliases.get(f)) {
                (Some(h), _) => Pattern::Proj(h.orig.clone()),
                (None, Some(field)) => Pattern::Proj(field.clone()),
                (None, None) => p.clone(),
            },
            Pattern::Lit(Literal::Name(q)) => {
                if self.heads.contains_key(q) || self.cons.contains_key(q) {
                    self.problem(q, within, "is a quoted name");
                }
                p.clone()
            }
            Pattern::Var(_) | Pattern::Lit(_) | Pattern::Absurd(_) => p.clone(),
        }
    }

    fn clause(&self, within: &QName, c: &Clause) -> Clause {
        Clause {
            tel: c
                .tel
                .iter()
                .map(|b| Binder {
                    name: b.name.clone(),
                    ty: Rc::new(self.term(within, &b.ty)),
                })
                .collect(),
            pats: c
                .pats
                .iter()
                .map(|a| Arg {
                    info: a.info,
                    value: self.pattern(within, &a.value),
                })
                .collect(),
            body: c.body.as_ref().map(|b| Rc::new(self.term(within, b))),
        }
    }

    fn entry(&self, e: &Entry) -> Entry {
        Entry {
            name: e.name.clone(),
            ty: Rc::new(self.term(&e.name, &e.ty)),
            defn: match &e.defn {
                Defn::Function(cs) => {
                    Defn::Function(cs.iter().map(|c| self.clause(&e.name, c)).collect())
                }
                other => other.clone(),
            },
            fixity: e.fixity.clone(),
            principal: e.principal,
        }
    }
}

/// The type that the listed constructors of 'q' build, when it is not 'q' itself. A type none
/// of whose constructors builds another data type or record is no copy as far as its entry
/// shows, whatever else their types end in (a path constructor's ends in a path type: a higher
/// inductive type is no copy for having one). Such a type is refused only if it has no
/// constructor of its own and the type of one of its constructors cannot be read at all.
fn built(lib: &Library, q: &QName, names: &[QName]) -> Result<Option<QName>, Why> {
    let mut own = false;
    let mut types: Vec<&QName> = Vec::new();
    // a constructor whose type ends in neither: a path constructor, unless the dump is unreadable
    let mut paths = false;
    let mut unreadable: Option<Why> = None;
    for c in names {
        let ce = lib.entries.get(c).ok_or_else(|| Why::NoEntry(c.clone()))?;
        let (_, end) = result(&ce.ty);
        let Term::Def(head, _) = end else {
            unreadable.get_or_insert(Why::Parameters(
                "a constructor's type does not end in a type",
            ));
            continue;
        };
        if head == q {
            own = true;
            continue;
        }
        match lib.entries.get(head).map(|e| &e.defn) {
            Some(Defn::Data { .. } | Defn::Record { .. }) => types.push(head),
            Some(_) => paths = true,
            None => {
                unreadable.get_or_insert(Why::NoEntry(head.clone()));
            }
        }
    }
    let Some((first, rest)) = types.split_first() else {
        // nothing says it is a copy; without a constructor of its own, an unreadable constructor
        // is what it would have been read from
        return match unreadable {
            Some(why) if !own => Err(why),
            _ => Ok(None),
        };
    };
    if own || rest.iter().any(|t| t != first) {
        Err(Why::ConstructorsDisagree)
    } else if let Some(why) = unreadable {
        Err(why)
    } else if paths {
        Err(Why::PathConstructors)
    } else {
        Ok(Some((*first).clone()))
    }
}

/// The original's 'opars' parameters as terms over the copy's 'pars' parameters, read off the
/// types of the copy's constructors 'names' (which must all say the same), and each
/// constructor's number of fields.
fn parameters(
    lib: &Library,
    pars: usize,
    opars: usize,
    names: &[QName],
) -> Result<(Args, Vec<usize>), Why> {
    let mut found: Option<Args> = None;
    let mut arities = Vec::new();
    for c in names {
        let ce = lib.entries.get(c).ok_or_else(|| Why::NoEntry(c.clone()))?;
        let (n, end) = result(&ce.ty);
        let Term::Def(_, oargs) = end else {
            return Err(Why::Parameters(
                "a constructor's type does not end in a type",
            ));
        };
        if n < pars {
            return Err(Why::Parameters(
                "a constructor's type binds fewer variables than the copy has parameters",
            ));
        }
        if oargs.len() < opars {
            return Err(Why::Parameters(
                "the original is applied to fewer arguments than it has parameters",
            ));
        }
        let fields = n - pars;
        let mut args = Args::new();
        for a in &oargs[..opars] {
            if mentions_below(&a.value, fields) {
                return Err(Why::Parameters(
                    "a parameter of the original is given by a term that mentions the constructor's own arguments",
                ));
            }
            args.push(Arg {
                info: a.info,
                value: Rc::new(db::shift(&a.value, -(fields as isize), 0)),
            });
        }
        match &found {
            Some(f) if *f != args => return Err(Why::ConstructorsDisagree),
            _ => found = Some(args),
        }
        arities.push(fields);
    }
    // (a type with no constructor is never asked about: nothing shows what it copies)
    found
        .map(|args| (args, arities))
        .ok_or(Why::Parameters("it lists no constructor"))
}

/// The data types and records of 'lib' that are copies, as far as their own entries show, and
/// the ones that look like copies and cannot be read.
fn candidates(lib: &Library, banned: &HashSet<QName>) -> (Vec<Candidate>, Vec<Refusal>) {
    let mut out = Vec::new();
    let mut refused = Vec::new();
    for q in &lib.order {
        if banned.contains(q) {
            continue;
        }
        let e = &lib.entries[q];
        let read = match &e.defn {
            Defn::Data { pars, cons } => read_data(lib, q, *pars, cons),
            Defn::Record { con, fields } => read_record(lib, q, e, con, fields),
            _ => continue,
        };
        match read {
            Ok(Some(c)) => out.push(c),
            Ok(None) => {}
            Err(why) => refused.push(Refusal {
                copy: q.clone(),
                why,
            }),
        }
    }
    (out, refused)
}

/// The copy's names against the original's, position by position. A name of the original may
/// stand where the original lists it (read_data and read_record say when); anywhere else such a
/// name refuses.
fn paired(what: &'static str, copy: &[QName], orig: &[QName]) -> Result<(), Why> {
    if copy.len() != orig.len() {
        return Err(Why::Count {
            what,
            copy: copy.len(),
            orig: orig.len(),
        });
    }
    for (c, o) in copy.iter().zip(orig) {
        if last_part(c) != last_part(o) {
            return Err(Why::Names {
                copy: c.clone(),
                orig: o.clone(),
            });
        }
    }
    match copy
        .iter()
        .zip(orig)
        .find(|(c, o)| orig.contains(c) && c != o)
    {
        Some((c, _)) => Err(Why::ListsTheOriginals(c.clone())),
        None => Ok(()),
    }
}

fn read_data(
    lib: &Library,
    q: &QName,
    pars: usize,
    cons: &[QName],
) -> Result<Option<Candidate>, Why> {
    let Some(orig) = built(lib, q, cons)? else {
        return Ok(None);
    };
    let Some(Defn::Data {
        pars: opars,
        cons: ocons,
    }) = lib.entries.get(&orig).map(|o| &o.defn)
    else {
        return Err(Why::NotOfItsKind(orig));
    };
    // A module application whose using-list names SOME constructors of a data type and not the
    // type ('open PV (suc (suc zero)) using (one)') makes Agda copy those constructors and the
    // type, and the copy lists the other constructors as the original's own names. Such a name,
    // where the original lists it, is no copy. It needs no rewriting: a term of it carries the
    // ORIGINAL's parameters, wherever it is written (fixtures/ownership's UV2.dump has 'w =
    // PV.two zero (suc zero)', written after the open, with the original's one parameter first;
    // the number follows the name in every shape tried, whether the copy has fewer, as many or
    // more parameters). The parameters are read off the COPIED constructors alone.
    paired("constructors", cons, ocons)?;
    let copied: Vec<QName> = cons
        .iter()
        .zip(ocons)
        .filter(|(c, oc)| c != oc)
        .map(|(c, _)| c.clone())
        .collect();
    if copied.is_empty() {
        return Err(match cons.first() {
            Some(_) => Why::OnlyTheOriginals,
            None => Why::Parameters("it lists no constructor"),
        });
    }
    let (args, copied_arities) = parameters(lib, pars, *opars, &copied)?;
    let mut copied_arities = copied_arities.into_iter();
    let mut pairs = Vec::new();
    for (c, oc) in cons.iter().zip(ocons) {
        let oe = lib
            .entries
            .get(oc)
            .ok_or_else(|| Why::NoEntry(oc.clone()))?;
        if c == oc {
            continue;
        }
        let fields = copied_arities
            .next()
            .expect("one arity for each copied constructor");
        if pi_arity(&oe.ty) != opars + fields {
            return Err(Why::TypeDisagrees(c.clone()));
        }
        pairs.push(ConPair {
            copy: c.clone(),
            orig: oc.clone(),
            fields,
        });
    }
    Ok(Some(Candidate {
        copy: q.clone(),
        kind: Kind::Data,
        head: Head {
            orig,
            pars,
            args,
            binders: binders(&lib.entries[q].ty, pars),
        },
        cons: pairs,
        fields: Vec::new(),
    }))
}

fn read_record(
    lib: &Library,
    q: &QName,
    e: &Entry,
    con: &QName,
    fields: &[Arg<QName>],
) -> Result<Option<Candidate>, Why> {
    let Some(orig) = built(lib, q, std::slice::from_ref(con))? else {
        return Ok(None);
    };
    let Some(oe) = lib.entries.get(&orig) else {
        return Err(Why::NoEntry(orig));
    };
    let Defn::Record {
        con: ocon,
        fields: ofields,
    } = &oe.defn
    else {
        return Err(Why::NotOfItsKind(orig));
    };
    let own: Vec<QName> = fields.iter().map(|f| f.value.clone()).collect();
    let theirs: Vec<QName> = ofields.iter().map(|f| f.value.clone()).collect();
    // As for a data type's constructors (read_data): a using-list that names the record's
    // CONSTRUCTOR and not its fields ('open P a using (mkR)') copies the constructor and the
    // record, and the copy lists the fields under the original's own names. Such a name, where
    // the original lists it, is no copy. The constructor itself must be a copy: the parameters
    // are read off its type.
    paired("fields", &own, &theirs)?;
    if con == ocon {
        return Err(Why::OnlyTheOriginals);
    }
    let pars = pi_arity(&e.ty);
    let (args, arities) = parameters(lib, pars, pi_arity(&oe.ty), std::slice::from_ref(con))?;
    if arities[0] != own.len() {
        return Err(Why::TypeDisagrees(con.clone()));
    }
    // a copied field is a function defined as the original field: its definition must name the
    // field paired with it
    for (f, of) in own.iter().zip(&theirs).filter(|(f, of)| f != of) {
        let fe = lib.entries.get(f).ok_or_else(|| Why::NoEntry(f.clone()))?;
        let Defn::Function(cs) = &fe.defn else {
            return Err(Why::FieldDefinition(f.clone()));
        };
        let mut refs = Vec::new();
        clauses_refs(cs, &mut refs);
        if !refs.contains(of) {
            return Err(Why::FieldDefinition(f.clone()));
        }
    }
    Ok(Some(Candidate {
        copy: q.clone(),
        kind: Kind::Record,
        head: Head {
            orig,
            pars,
            args,
            binders: binders(&e.ty, pars),
        },
        cons: vec![ConPair {
            copy: con.clone(),
            orig: ocon.clone(),
            fields: own.len(),
        }],
        // (the copied fields alone: an original's own name is not rewritten)
        fields: own
            .into_iter()
            .zip(theirs)
            .filter(|(f, of)| f != of)
            .collect(),
    }))
}

fn build_maps(lib: &Library, cands: &[Candidate]) -> (Maps, Vec<Refusal>) {
    let mut maps = Maps {
        heads: HashMap::new(),
        cons: HashMap::new(),
        owner: HashMap::new(),
        seconds: Vec::new(),
        field_aliases: HashMap::new(),
        problems: RefCell::new(Vec::new()),
    };
    for c in cands {
        maps.heads.insert(c.copy.clone(), c.head.clone());
        // a field takes its record's parameters hidden
        let hidden = |info: ArgInfo| ArgInfo {
            visibility: Visibility::Hidden,
            ..info
        };
        for (f, of) in &c.fields {
            maps.heads.insert(
                f.clone(),
                Head {
                    orig: of.clone(),
                    pars: c.head.pars,
                    args: c
                        .head
                        .args
                        .iter()
                        .map(|a| Arg {
                            info: hidden(a.info),
                            value: a.value.clone(),
                        })
                        .collect(),
                    binders: c
                        .head
                        .binders
                        .iter()
                        .map(|(info, x)| (hidden(*info), x.clone()))
                        .collect(),
                },
            );
            maps.owner.insert(f.clone(), c.copy.clone());
        }
        for k in &c.cons {
            maps.cons.insert(
                k.copy.clone(),
                Con {
                    orig: k.orig.clone(),
                    copy_pars: c.head.pars,
                    orig_pars: c.head.args.len(),
                    fields: k.fields,
                },
            );
            maps.owner.insert(k.copy.clone(), c.copy.clone());
        }
    }
    // the second name of a copied constructor: an entry 'data-cons D' for a copied D that D's
    // own list does not hold
    let mut refused = Vec::new();
    let mut second = Vec::new();
    for q in &lib.order {
        let Defn::DataCons { data, .. } = &lib.entries[q].defn else {
            continue;
        };
        if maps.cons.contains_key(q) {
            continue;
        }
        let Some(c) = cands.iter().find(|c| c.copy == *data) else {
            continue;
        };
        match c.cons.iter().find(|k| last_part(&k.copy) == last_part(q)) {
            Some(k) => second.push((
                q.clone(),
                k.copy.clone(),
                maps.cons[&k.copy].clone(),
                data.clone(),
            )),
            None => refused.push(Refusal {
                copy: data.clone(),
                why: Why::SecondName(q.clone()),
            }),
        }
    }
    for (q, listed, con, data) in second {
        maps.owner.insert(q.clone(), data);
        maps.seconds.push((q.clone(), listed));
        maps.cons.insert(q, con);
    }
    // a function that is a field: one clause whose patterns are all variables and whose body is
    // 'λ r → f … r' for a field f (copied or not) of its own last name
    for q in &lib.order {
        let Defn::Function(cs) = &lib.entries[q].defn else {
            continue;
        };
        if maps.heads.contains_key(q) {
            continue;
        }
        let [clause] = &cs[..] else { continue };
        let Some(Term::Lam(_, _, body)) = clause.body.as_deref() else {
            continue;
        };
        let Term::Def(f, args) = &**body else {
            continue;
        };
        let is_field = lib
            .entries
            .values()
            .any(|e| matches!(&e.defn, Defn::Record { fields, .. } if fields.iter().any(|x| x.value == *f)));
        if is_field
            && last_part(f) == last_part(q)
            && clause
                .pats
                .iter()
                .all(|p| matches!(p.value, Pattern::Var(_)))
            && matches!(args.last().map(|a| &*a.value), Some(Term::Var(0, sp)) if sp.is_empty())
        {
            let field = maps.heads.get(f).map_or(f, |h| &h.orig);
            maps.field_aliases.insert(q.clone(), field.clone());
        }
    }
    // a parameter of the original may itself be given by a copy (a module applied at a type
    // that another application copied): the arguments are rewritten until they mention none
    let mut rounds = 0;
    loop {
        let mut changed = Vec::new();
        for c in cands {
            let new = maps.args(&c.copy, &maps.heads[&c.copy].args);
            if new != maps.heads[&c.copy].args {
                changed.push((c, new));
            }
        }
        if changed.is_empty() {
            break;
        }
        rounds += 1;
        if rounds > cands.len() {
            refused.extend(changed.iter().map(|(c, _)| Refusal {
                copy: c.copy.clone(),
                why: Why::Parameters(
                    "they are given by copies whose own parameters lead back to it",
                ),
            }));
            break;
        }
        for (c, new) in changed {
            for (f, _) in &c.fields {
                // (a field takes its record's parameters hidden: only the terms change)
                let head = maps.heads.get_mut(f).expect("every field has its head");
                for (old, new) in head.args.iter_mut().zip(&new) {
                    old.value = new.value.clone();
                }
            }
            maps.heads
                .get_mut(&c.copy)
                .expect("every candidate has its head")
                .args = new;
        }
    }
    (maps, refused)
}

/// Is Agda's type of each name of the copy the original's at the parameters read off?
fn check_types(lib: &Library, maps: &Maps, c: &Candidate) -> Result<(), Why> {
    // (the parameters as build_maps left them: rewritten until they mention no copy)
    let head = &maps.heads[&c.copy];
    let fields = projections(lib);
    let agrees = |copy: &QName, orig: &QName| -> Result<(), Why> {
        let disagrees = || Why::TypeDisagrees(copy.clone());
        let ce = lib
            .entries
            .get(copy)
            .ok_or_else(|| Why::NoEntry(copy.clone()))?;
        let oe = lib
            .entries
            .get(orig)
            .ok_or_else(|| Why::NoEntry(orig.clone()))?;
        let mine = past(&ce.ty, head.pars).ok_or_else(disagrees)?;
        let theirs = past(&oe.ty, head.args.len()).ok_or_else(disagrees)?;
        // the record constructors and fields a projection is computed by are originals' on
        // both sides once the maps have rewritten them
        if same_type(
            &projected(&fields, &maps.term(copy, mine)),
            &projected(&fields, &maps.term(copy, &instantiate(theirs, &head.args))),
        ) {
            Ok(())
        } else {
            Err(disagrees())
        }
    };
    agrees(&c.copy, &c.head.orig)?;
    for k in &c.cons {
        agrees(&k.copy, &k.orig)?;
    }
    for (f, of) in &c.fields {
        agrees(f, of)?;
    }
    for (second, listed) in &maps.seconds {
        if let Some(k) = c.cons.iter().find(|k| k.copy == *listed) {
            agrees(second, &k.orig)?;
        }
    }
    Ok(())
}

/// Every name an entry mentions, in its type and in its definition.
fn entry_refs(e: &Entry) -> Vec<QName> {
    let mut out = Vec::new();
    term_refs(&e.ty, &mut out);
    match &e.defn {
        Defn::Function(cs) => clauses_refs(cs, &mut out),
        Defn::Data { cons, .. } => out.extend(cons.iter().cloned()),
        Defn::Record { con, fields } => {
            out.push(con.clone());
            out.extend(fields.iter().map(|f| f.value.clone()));
        }
        Defn::DataCons { data, .. } => out.push(data.clone()),
        Defn::Axiom | Defn::Prim | Defn::Error => {}
    }
    out
}

/// One try at resolving every copy that is not banned.
enum Attempt {
    /// these copies cannot be resolved: ban them and try again without them
    Refused(Vec<Refusal>),
    /// resolved (or nothing to resolve)
    Done(Option<Resolved>),
}

struct Resolved {
    order: Vec<QName>,
    entries: HashMap<QName, Entry>,
