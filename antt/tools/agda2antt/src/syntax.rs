// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Agda's reflected syntax as the dump delivers it (Agda.Builtin.Reflection's Term, Pattern,
//! Clause, Definition, restricted to what agda/Agda2Antt.agda renders), and its decoding
//! from S-expressions.

use crate::sexp::Sexp;
use std::fmt;
use std::rc::Rc;

/// A qualified Agda name with its internal identity. Equality and hashing are by identity
/// (index, module hash); 'text' is what primShowQName printed.
#[derive(Clone, Debug)]
pub struct QName {
    pub text: Rc<str>,
    pub idx: u64,
    pub module_hash: u64,
}

impl PartialEq for QName {
    fn eq(&self, o: &Self) -> bool {
        self.idx == o.idx && self.module_hash == o.module_hash
    }
}
impl Eq for QName {}
impl std::hash::Hash for QName {
    fn hash<H: std::hash::Hasher>(&self, h: &mut H) {
        self.idx.hash(h);
        self.module_hash.hash(h);
    }
}
impl PartialOrd for QName {
    fn partial_cmp(&self, o: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(o))
    }
}
impl Ord for QName {
    fn cmp(&self, o: &Self) -> std::cmp::Ordering {
        (&*self.text, self.idx, self.module_hash).cmp(&(&*o.text, o.idx, o.module_hash))
    }
}
impl fmt::Display for QName {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.text)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Visibility {
    Visible,
    Hidden,
    Instance,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ArgInfo {
    pub visibility: Visibility,
    pub relevant: bool,
    /// quantity-ω (true) or quantity-0 (false)
    pub omega: bool,
}

impl ArgInfo {
    /// What Agda's mark on a binder or a field says, if it has one, and what leaving it out would
    /// do. antt has neither mark: what has one is printed as a hole (README, "Translation rules").
    pub fn mark(&self) -> Option<&'static str> {
        match (self.relevant, self.omega) {
            (false, _) => Some(
                "irrelevant ('.') in Agda, where any two values at that place count as equal: antt has no such mark, and without it the type is another type. A hand-written override can supply what stands for it (tools/agda2antt/README.md, \"The port tree\")",
            ),
            (true, false) => Some(
                "erased ('@0') in Agda: antt has no such mark, and without it what Agda forbids of an erased thing is allowed. If the mark is no part of what is stated, take it out of the Agda source, or the flag that puts it there (--erase-record-parameters)",
            ),
            (true, true) => None,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Arg<T> {
    pub info: ArgInfo,
    pub value: T,
}

/// Decoded faithfully; the emitter reads some variants only through Debug (in hole texts).
#[allow(dead_code)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Sort {
    Set(Rc<Term>),
    Lit(u64),
    Prop(Rc<Term>),
    PropLit(u64),
    Inf(u64),
    Unknown,
}

/// Decoded faithfully; most literal kinds are reported, not translated.
#[allow(dead_code)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Literal {
    Nat(u64),
    Word64(u64),
    Float(String),
    Char(String),
    String(String),
    Name(QName),
    Meta(String),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Term {
    Var(usize, Vec<Arg<Rc<Term>>>),
    Con(QName, Vec<Arg<Rc<Term>>>),
    Def(QName, Vec<Arg<Rc<Term>>>),
    Lam(Visibility, String, Rc<Term>),
    PatLam(Vec<Clause>, Vec<Arg<Rc<Term>>>),
    Pi(Arg<Rc<Term>>, String, Rc<Term>),
    Sort(Sort),
    Lit(Literal),
    Meta(String, Vec<Arg<Rc<Term>>>),
    Unknown,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Pattern {
    Con(QName, Vec<Arg<Pattern>>),
    Dot(Rc<Term>),
    Var(usize),
    Lit(Literal),
    Proj(QName),
    Absurd(usize),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Binder {
    pub name: String,
    pub ty: Rc<Term>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Clause {
    pub tel: Vec<Binder>,
    pub pats: Vec<Arg<Pattern>>,
    /// None for an absurd clause.
    pub body: Option<Rc<Term>>,
}

impl Clause {
    /// Whether the clause binds exactly the first binders of its function's type, by plain
    /// variables, in order.
    pub fn binds_leading_binders(&self) -> bool {
        let p = self.pats.len();
        self.tel.len() == p
            && (self.pats.iter().enumerate()).all(|(j, a)| a.value == Pattern::Var(p - 1 - j))
    }
}

#[derive(Clone, Debug)]
pub enum Defn {
    Function(Vec<Clause>),
    Data {
        pars: usize,
        cons: Vec<QName>,
    },
    Record {
        con: QName,
        fields: Vec<Arg<QName>>,
    },
    /// A constructor, with the data type (or record) it belongs to.
    DataCons {
        data: QName,
        erased: bool,
    },
    Axiom,
    Prim,
    /// getType/getDefinition failed inside Agda (reported, not fatal).
    Error,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Assoc {
    Left,
    Right,
    Non,
}

/// Dumped for a future infix printer; applications are printed prefix today.
#[allow(dead_code)]
#[derive(Clone, Debug)]
pub struct Fixity {
    pub assoc: Assoc,
    /// None = Agda's 'unrelated' (no declared precedence).
    pub prec: Option<f64>,
}

#[derive(Clone, Debug)]
pub struct Entry {
    pub name: QName,
    pub ty: Rc<Term>,
    pub defn: Defn,
    #[allow(dead_code)]
    pub fixity: Fixity,
    pub principal: Principal,
}

/// Which argument of a function Agda treats it as a projection of (Agda2Antt.agda 'rprincipal').
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Principal {
    /// the dump is older than this record
    NotSaid,
    /// Agda would not elaborate the function's bare name
    Unknown,
    None,
    /// counted from 0 among the binders of the function's type
    At(usize),
}

#[derive(Debug)]
pub struct DecodeError(pub String);

impl fmt::Display for DecodeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "dump decode error: {}", self.0)
    }
}
impl std::error::Error for DecodeError {}

type R<T> = Result<T, DecodeError>;

fn bad(what: &str, s: &Sexp) -> DecodeError {
    let shown = format!("{s:?}");
    // cut at a character boundary: names and strings in a dump are full of non-ASCII
    let shown = match shown.char_indices().nth(200) {
        Some((at, _)) => format!("{}...", &shown[..at]),
        None => shown,
    };
    DecodeError(format!("expected {what}, found {shown}"))
}

fn list<'a>(s: &'a Sexp, tag: &str) -> R<&'a [Sexp]> {
    match s.as_list() {
        Some(items) if items.first().and_then(Sexp::as_atom) == Some(tag) => Ok(&items[1..]),
        _ => Err(bad(&format!("({tag} ...)"), s)),
    }
}

fn atom(s: &Sexp) -> R<&str> {
    s.as_atom().ok_or_else(|| bad("an atom", s))
}

fn num(s: &Sexp) -> R<u64> {
    atom(s)?.parse().map_err(|_| bad("a number", s))
}

fn string(s: &Sexp) -> R<String> {
    match s {
        Sexp::Str(x) => Ok(x.clone()),
        _ => Err(bad("a string", s)),
    }
}

pub(crate) fn qname(s: &Sexp) -> R<QName> {
    match s {
        Sexp::Name(t, i, m) => Ok(QName {
            text: t.as_str().into(),
            idx: *i,
            module_hash: *m,
        }),
        _ => Err(bad("a [name]", s)),
    }
}

fn arg_info(s: &Sexp) -> R<ArgInfo> {
    let a = atom(s)?;
    let mut cs = a.chars();
    let (Some(v), Some(r), Some(q), None) = (cs.next(), cs.next(), cs.next(), cs.next()) else {
        return Err(bad("arg info (three letters)", s));
    };
    let visibility = match v {
        'v' => Visibility::Visible,
        'h' => Visibility::Hidden,
        'i' => Visibility::Instance,
        _ => return Err(bad("visibility", s)),
    };
    Ok(ArgInfo {
        visibility,
        relevant: r == 'r',
        omega: q == 'w',
    })
}

fn args(items: &[Sexp]) -> R<Vec<Arg<Rc<Term>>>> {
    items
        .iter()
        .map(|s| {
            let a = list(s, "arg")?;
            if a.len() != 2 {
                return Err(bad("(arg info term)", s));
            }
            Ok(Arg {
                info: arg_info(&a[0])?,
                value: Rc::new(term(&a[1])?),
            })
        })
        .collect()
}

fn literal(s: &Sexp) -> R<Literal> {
    let items = s.as_list().ok_or_else(|| bad("a literal", s))?;
    let tag = items
        .first()
        .and_then(Sexp::as_atom)
        .ok_or_else(|| bad("a literal", s))?;
    let x = items.get(1).ok_or_else(|| bad("a literal payload", s))?;
    Ok(match tag {
        "nat" => Literal::Nat(num(x)?),
        "w64" => Literal::Word64(num(x)?),
        "float" => Literal::Float(string(x)?),
        "char" => Literal::Char(atom(x).map(str::to_string).or_else(|_| string(x))?),
        "string" => Literal::String(string(x)?),
        "qname" => Literal::Name(qname(x)?),
        "lmeta" => Literal::Meta(string(x)?),
        _ => return Err(bad("a literal tag", s)),
    })
}

fn sort(s: &Sexp) -> R<Sort> {
    if s.as_atom() == Some("(sunknown)") {
        return Ok(Sort::Unknown);
    }
    let items = s.as_list().ok_or_else(|| bad("a sort", s))?;
    if items.len() == 1 && items[0].as_atom() == Some("sunknown") {
        return Ok(Sort::Unknown);
    }
    let tag = items
        .first()
        .and_then(Sexp::as_atom)
        .ok_or_else(|| bad("a sort", s))?;
    let x = items.get(1).ok_or_else(|| bad("a sort payload", s))?;
    Ok(match tag {
        "set" => Sort::Set(Rc::new(term(x)?)),
        "slit" => Sort::Lit(num(x)?),
        "prop" => Sort::Prop(Rc::new(term(x)?)),
        "plit" => Sort::PropLit(num(x)?),
        "inf" => Sort::Inf(num(x)?),
        _ => return Err(bad("a sort tag", s)),
    })
}

pub fn term(s: &Sexp) -> R<Term> {
    let items = s.as_list().ok_or_else(|| bad("a term", s))?;
    let tag = items
        .first()
        .and_then(Sexp::as_atom)
        .ok_or_else(|| bad("a term", s))?;
    let rest = &items[1..];
    Ok(match tag {
        "var" => Term::Var(num(&rest[0])? as usize, args(&rest[1..])?),
        "con" => Term::Con(qname(&rest[0])?, args(&rest[1..])?),
        "def" => Term::Def(qname(&rest[0])?, args(&rest[1..])?),
        "lam" => {
            let v = arg_info(&Sexp::Atom(format!("{}rw", atom(&rest[0])?)))?.visibility;
            Term::Lam(v, string(&rest[1])?, Rc::new(term(&rest[2])?))
        }
        "plam" => Term::PatLam(clauses(list(&rest[0], "clauses")?)?, args(&rest[1..])?),
        "pi" => Term::Pi(
            Arg {
                info: arg_info(&rest[0])?,
                value: Rc::new(term(&rest[2])?),
            },
            string(&rest[1])?,
            Rc::new(term(&rest[3])?),
        ),
        "sort" => Term::Sort(sort(&rest[0])?),
        "lit" => Term::Lit(literal(&rest[0])?),
        "meta" => Term::Meta(string(&rest[0])?, args(&rest[1..])?),
        "unknown" => Term::Unknown,
        _ => return Err(bad("a term tag", s)),
    })
}

fn pattern(s: &Sexp) -> R<Pattern> {
    let items = s.as_list().ok_or_else(|| bad("a pattern", s))?;
    let tag = items
        .first()
        .and_then(Sexp::as_atom)
        .ok_or_else(|| bad("a pattern", s))?;
    let rest = &items[1..];
    Ok(match tag {
        "pcon" => Pattern::Con(qname(&rest[0])?, arg_patterns(&rest[1..])?),
        "pdot" => Pattern::Dot(Rc::new(term(&rest[0])?)),
        "pvar" => Pattern::Var(num(&rest[0])? as usize),
        "plit" => Pattern::Lit(literal(&rest[0])?),
        "pproj" => Pattern::Proj(qname(&rest[0])?),
        "pabsurd" => Pattern::Absurd(num(&rest[0])? as usize),
        _ => return Err(bad("a pattern tag", s)),
    })
}

fn arg_patterns(items: &[Sexp]) -> R<Vec<Arg<Pattern>>> {
    items
        .iter()
        .map(|s| {
            let a = list(s, "arg")?;
            Ok(Arg {
                info: arg_info(&a[0])?,
                value: pattern(&a[1])?,
            })
        })
        .collect()
}

fn telescope(items: &[Sexp]) -> R<Vec<Binder>> {
    items
        .iter()
        .map(|s| {
            let b = list(s, "b")?;
            // b[1] is the binder's arg-info; visibility is recoverable from the patterns
            arg_info(&b[1])?;
            Ok(Binder {
                name: string(&b[0])?,
                ty: Rc::new(term(&b[2])?),
            })
        })
        .collect()
}

fn clauses(items: &[Sexp]) -> R<Vec<Clause>> {
    items
        .iter()
        .map(|s| {
            let t = s.tag().ok_or_else(|| bad("a clause", s))?;
            let rest = &s.as_list().unwrap()[1..];
            let tel = telescope(list(&rest[0], "tel")?)?;
            let pats = arg_patterns(list(&rest[1], "pats")?)?;
            match t {
                "clause" => Ok(Clause {
                    tel,
                    pats,
                    body: Some(Rc::new(term(&rest[2])?)),
                }),
                "absurd-clause" => Ok(Clause {
                    tel,
                    pats,
                    body: None,
                }),
                _ => Err(bad("clause or absurd-clause", s)),
            }
        })
        .collect()
}

fn defn(s: &Sexp) -> R<Defn> {
